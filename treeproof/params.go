// Package treeproof implements the TreeProof step circuit, its baselines and a
// plain reference implementation of the binary-tree (Fenwick) mechanism.
package treeproof

import (
	"fmt"
	"math"
	"math/big"
	"sync"
)

// Params fixes one instance of the protocol.
type Params struct {
	L        int     // top level; the horizon is T < 2^(L+1), with L+1 frontier slots
	B        int     // records per batch (power of two)
	Kappa    int     // sampler precision in bits
	Sigma    float64 // discrete Gaussian parameter
	TailMult int     // tail cut tau = TailMult * Sigma
}

// DefaultParams are the parameters used throughout the paper.
func DefaultParams() Params {
	return Params{L: 13, B: 64, Kappa: 128, Sigma: 1024, TailMult: 12}
}

func (p Params) Slots() int { return p.L + 1 }
func (p Params) Tau() int   { return int(math.Ceil(float64(p.TailMult) * p.Sigma)) }
func (p Params) key() string {
	return fmt.Sprintf("%d/%g/%d", p.Kappa, p.Sigma, p.TailMult)
}

// expNeg returns exp(-x) for x >= 0 with the precision of x.
func expNeg(x *big.Float) *big.Float {
	prec := x.Prec()
	// argument reduction: exp(-x) = exp(-x/2^k)^(2^k)
	k := 0
	y := new(big.Float).SetPrec(prec).Set(x)
	half := big.NewFloat(0.5)
	for y.Cmp(half) > 0 {
		y.Quo(y, big.NewFloat(2))
		k++
	}
	sum := new(big.Float).SetPrec(prec).SetInt64(1)
	term := new(big.Float).SetPrec(prec).SetInt64(1)
	eps := new(big.Float).SetPrec(prec).SetMantExp(big.NewFloat(1), -int(prec)-8)
	for n := int64(1); n < 400; n++ {
		term.Mul(term, y)
		term.Quo(term, new(big.Float).SetPrec(prec).SetInt64(n))
		if n%2 == 1 {
			sum.Sub(sum, term)
		} else {
			sum.Add(sum, term)
		}
		if term.Cmp(eps) < 0 {
			break
		}
	}
	for i := 0; i < k; i++ {
		sum.Mul(sum, sum)
	}
	return sum
}

// CDT returns the cumulative table Theta with tau+2 entries:
// Theta[0] = 0 and Theta[m+1] = theta_m = floor(2^kappa * Pr[|X| <= m | |X| <= tau]),
// with Theta[tau+1] = 2^kappa. Magnitude m is selected when Theta[m] <= v < Theta[m+1].
func (p Params) CDT() []*big.Int {
	cdtMu.Lock()
	defer cdtMu.Unlock()
	if t, ok := cdtCache[p.key()]; ok {
		return t
	}
	const prec = 384
	tau := p.Tau()
	two := new(big.Float).SetPrec(prec).SetFloat64(2 * p.Sigma * p.Sigma)
	w := make([]*big.Float, tau+1)
	total := new(big.Float).SetPrec(prec)
	for z := 0; z <= tau; z++ {
		x := new(big.Float).SetPrec(prec).SetInt64(int64(z) * int64(z))
		x.Quo(x, two)
		w[z] = expNeg(x)
		if z == 0 {
			total.Add(total, w[z])
		} else {
			total.Add(total, w[z])
			total.Add(total, w[z])
		}
	}
	scale := new(big.Float).SetPrec(prec).SetInt(new(big.Int).Lsh(big.NewInt(1), uint(p.Kappa)))
	table := make([]*big.Int, tau+2)
	table[0] = big.NewInt(0)
	cum := new(big.Float).SetPrec(prec)
	for m := 0; m <= tau; m++ {
		cum.Add(cum, w[m])
		if m > 0 {
			cum.Add(cum, w[m])
		}
		q := new(big.Float).SetPrec(prec).Quo(cum, total)
		q.Mul(q, scale)
		th, _ := q.Int(nil)
		table[m+1] = th
	}
	table[tau+1] = new(big.Int).Lsh(big.NewInt(1), uint(p.Kappa))
	cdtCache[p.key()] = table
	return table
}

var (
	cdtMu    sync.Mutex
	cdtCache = map[string][]*big.Int{}
)

// Magnitude returns the unique m with Theta[m] <= v < Theta[m+1].
func Magnitude(table []*big.Int, v *big.Int) int {
	lo, hi := 0, len(table)-2 // m ranges over [0, tau]
	for lo < hi {
		mid := (lo + hi) / 2
		if v.Cmp(table[mid+1]) < 0 {
			hi = mid
		} else {
			lo = mid + 1
		}
	}
	return lo
}

// SampleFromU maps a canonical field element u to a noise value: bit 0 is the
// sign, bits 1..kappa form v, and the magnitude is read from the table.
func (p Params) SampleFromU(u *big.Int) int64 {
	b := u.Bit(0)
	v := new(big.Int).Rsh(u, 1)
	mask := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), uint(p.Kappa)), big.NewInt(1))
	v.And(v, mask)
	m := int64(Magnitude(p.CDT(), v))
	if b == 1 {
		return -m
	}
	return m
}

// SamplerSD returns the bound of the sampler-accuracy lemma,
// (tau+1) 2^-kappa + 2 exp(-tau^2 / 2 sigma^2), as log2.
func (p Params) SamplerSDLog2() float64 {
	tau := float64(p.Tau())
	a := math.Log2(tau+1) - float64(p.Kappa)
	b := 1 - (tau*tau/(2*p.Sigma*p.Sigma))/math.Ln2
	m := math.Max(a, b)
	return m + math.Log2(math.Exp2(a-m)+math.Exp2(b-m))
}
