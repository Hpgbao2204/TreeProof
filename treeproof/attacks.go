package treeproof

import "github.com/consensys/gnark-crypto/ecc/bn254/fr"

// Attack is one deviation of a malicious curator, applied to an honest witness.
type Attack struct {
	Name string
	Do   func(w *Witness, p Params)
}

// Attacks lists the deviations that the step relation must reject. Each one
// leaves the public statement of the *previous* release untouched.
func Attacks() []Attack {
	one := func() fr.Element { var e fr.Element; e.SetOne(); return e }
	return []Attack{
		{"re-roll: fresh noise for a reused node", func(w *Witness, p Params) {
			i := topSlot(w)
			w.ENew[i]++
			recommit(w)
		}},
		{"re-roll: open previous state with other noise", func(w *Witness, p Params) { w.E[topSlot(w)]++ }},
		{"rewrite: change a committed record", func(w *Witness, p Params) { w.Batch.Flag[0] ^= 1 }},
		{"rewrite: change an absorbed partial sum", func(w *Witness, p Params) {
			i := topSlot(w)
			w.ANew[i] += 5
			recommit(w)
		}},
		{"grind: noise not derived from (k, beta, t)", func(w *Witness, p Params) {
			i := Nu(w.St.T)
			w.ENew[i] += 3
			w.St.Y += 3
			recommit(w)
		}},
		{"grind: different beacon value", func(w *Witness, p Params) { w.St.Beta.Add(&w.St.Beta, ptr(one())) }},
		{"grind: different key", func(w *Witness, p Params) { w.K.Add(&w.K, ptr(one())) }},
		{"skip: step index t+1", func(w *Witness, p Params) { w.St.T++ }},
		{"fork: previous digest of another history", func(w *Witness, p Params) { w.St.SPrev.Add(&w.St.SPrev, ptr(one())) }},
		{"bias: shift the released value", func(w *Witness, p Params) { w.St.Y += 1 }},
	}
}

func ptr(e fr.Element) *fr.Element { return &e }

// topSlot returns a slot above nu(t) that is live, i.e. a reused node.
func topSlot(w *Witness) int {
	for i := len(w.ANew) - 1; i > Nu(w.St.T); i-- {
		if (w.St.T>>uint(i))&1 == 1 {
			return i
		}
	}
	return len(w.ANew) - 1
}

func recommit(w *Witness) { w.St.SNext = StateDigest(w.St.T, w.ANew, w.ENew, w.ZNew) }

// AttackWitness produces an honest witness at a step with a reused node.
func AttackWitness(p Params) Witness {
	c := NewCurator(p)
	var w Witness
	for step := 1; step <= 7; step++ { // t = 7 = 111b: slots 1 and 2 are reused
		w = c.Step(NewBatch(p.B, 1+step%3), RandBeacon())
	}
	return w
}
