package treeproof

import (
	"crypto/sha256"

	"github.com/consensys/gnark-crypto/ecc/bn254/fr"
	"github.com/consensys/gnark-crypto/ecc/bn254/fr/poseidon2"
	gcHash "github.com/consensys/gnark-crypto/hash"
	"github.com/consensys/gnark/frontend"
	"github.com/consensys/gnark/std/hash"
	permposeidon2 "github.com/consensys/gnark/std/permutation/poseidon2"
)

// Domain separates the uses of the algebraic hash. Every domain has a fixed
// arity, and the domain is encoded in the initial value of the Merkle-Damgard
// chain, IV_d = SHA-256("TreeProof/v1/" || name) mod p. A distinct constant IV
// costs no constraint, and fixed arity per domain makes the unpadded chain
// prefix-free within a domain.
type Domain int

const (
	DomKey       Domain = iota // ck  = H_key(k, r_k)                     arity 2
	DomPRF                     // u_t = H_prf(k, beta_t, t)               arity 3
	DomLeaf                    // l_j = H_leaf(id_j, f_j, s_j)            arity 3
	DomNode                    // Merkle inner node H_node(left, right)   arity 2
	DomSlot                    // c_i = H_slot(a_i, e_i, z_i)             arity 3
	DomState                   // S_t = H_state(t, c_0, ..., c_L)         arity L+2
	DomSum                     // one-shot baseline: H_sum(X, z)          arity 2
	DomSumState                // one-shot baseline: H_sstate(t, c)       arity 2
	DomCount                   // chunk count cx = H_count(x, z)          arity 2
	DomChunks                  // chunked batch commitment H_chunks(cx..) arity C
	numDomains
)

var domainNames = [numDomains]string{"key", "prf", "leaf", "node", "slot", "state", "sum", "sumstate", "count", "chunks"}

// DomainName returns the label hashed into the IV of d.
func DomainName(d Domain) string { return domainNames[d] }

var domainIV = func() (iv [numDomains]fr.Element) {
	for d := range iv {
		s := sha256.Sum256([]byte("TreeProof/v1/" + domainNames[d]))
		iv[d].SetBytes(s[:]) // reduced mod p
	}
	return
}()

// DomainIV returns the initial value of domain d.
func DomainIV(d Domain) fr.Element { return domainIV[d] }

var compressor = poseidon2.NewCompressor(poseidon2.NewDefaultPermutation())

// HD is the native hash of domain d, identical to the in-circuit gadget hashD.
func HD(d Domain, xs ...fr.Element) fr.Element {
	h := gcHash.NewMerkleDamgardElement[fr.Element](compressor, domainIV[d])
	h.WriteElements(xs...)
	return h.SumDigest()
}

// hashD is HD in circuit.
func hashD(api frontend.API, d Domain, xs ...frontend.Variable) frontend.Variable {
	f, err := permposeidon2.NewPoseidon2(api)
	if err != nil {
		panic(err)
	}
	iv := domainIV[d]
	h := hash.NewMerkleDamgardHasher(api, f, iv)
	h.Write(xs...)
	return h.Sum()
}
