# Generalized Quaternion Rings over $\mathbb{Z}_n$ (`arXiv:2612.46262`)

A complete, self-contained, pure-Mathlib Lean 4 (`v4.35.0`) formalization of:

> P. Fortuny Ayuso, J. M. Grau Ribas, A. M. Oller-Marcén, and R. Sánchez Galán,
> *The number of isomorphism classes of generalized quaternion rings over $\mathbb{Z}_n$*,
> [`arXiv:2612.46262`](https://arxiv.org/abs/2612.46262) (December 2026).

## Main Results

All main results are stated over pure Mathlib (`QuaternionAlgebra (ZMod n) a 0 b`, `RingEquiv`, `Matrix`, `Nat.card`, `Nat.factorization`) in [`Challenge.lean`](Challenge.lean) with zero custom definitions (`definition_names: []`) and proved without `sorry` in [`QuaternionRingsZn/`](QuaternionRingsZn/) and [`Solution.lean`](Solution.lean):

1. **`QuaternionRingsZn.thm_multiplicative`** (*Lemma 2*): $\mathcal{N}(mn) = \mathcal{N}(m)\mathcal{N}(n)$ for coprime $m, n \ge 1$.
2. **`QuaternionRingsZn.thm_isometry_criterion`** (*Theorem 5 / Theorem A*): For $k \ge 2$, $H(c, d) \cong H(a, b)$ over $\mathbb{Z}/2^k\mathbb{Z}$ if and only if the ternary forms $\langle a, b, -ab \rangle$ and $\langle c, d, -cd \rangle$ are isometric over $\mathbb{Z}/2^k\mathbb{Z}$.
3. **`QuaternionRingsZn.thm_two_pow`** (*Remark 3, Proposition 13, Theorem 14 / Theorem C*): $\mathcal{N}(2^k) = 1, 1, 7, 16, 32, 56, 90, 138$ for $k = 0, \dots, 7$, $\mathcal{N}(2^k) = 8k^2 - 60k + 166$ and $\mathcal{N}(2^{k+1}) = \mathcal{N}(2^k) + 16k - 52$ for $k \ge 7$.
4. **`QuaternionRingsZn.thm_odd_prime_pow`** (*Self-contained proof of `[GMO18]`*): $\mathcal{N}(p^e) = 2e^2 + 2$ for every odd prime $p$ and $e \ge 1$.
5. **`QuaternionRingsZn.thm_main`** (*Theorem 1*): Complete closed formula for $\mathcal{N}(n)$ for every $n \ge 1$.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib commit: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Permitted axioms: `[propext, Quot.sound, Classical.choice]` (checked via [`Audit.lean`](Audit.lean))
- Palomar metadata: [`formalization.yaml`](formalization.yaml) (`v0.4`) and [`comparator.json`](comparator.json) (`enable_nanoda: true`, `definition_names: []`).
