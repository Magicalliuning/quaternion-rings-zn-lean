module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorization.Basic

public section

/-!
# Advertised statements: Generalized Quaternion Rings over `ZMod n`

Pure-Mathlib statement surface for all main theorems of:
P. Fortuny Ayuso, J. M. Grau Ribas, A. M. Oller-Marcén, and R. Sánchez Galán,
*The number of isomorphism classes of generalized quaternion rings over $\mathbb{Z}_n$*,
`arXiv:2612.46262` (December 2026).

For `n ≥ 1` and `a, b : ZMod n`, the generalized quaternion ring `H(a, b)` over `ℤ/nℤ` is
Mathlib's `QuaternionAlgebra (ZMod n) a 0 b` (free `ZMod n`-module with basis `1, i, j, ij` and
relations `i^2 = a`, `j^2 = b`, `i * j = - (j * i)`). The count `N(n)` of ring isomorphism classes
among these `n^2` rings is `Nat.card` of the quotient of `ZMod n × ZMod n` by ring isomorphism
`Nonempty (QuaternionAlgebra (ZMod n) p.1 0 p.2 ≃+* QuaternionAlgebra (ZMod n) q.1 0 q.2)`.
-/

/-- **Lemma 2 (`arXiv:2612.46262`)**: Multiplicativity `N(m * n) = N(m) * N(n)` for coprime
positive integers `m, n`. -/
theorem QuaternionRingsZn.thm_multiplicative
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    let N : ℕ → ℕ := fun k =>
      Nat.card (Quotient (Setoid.mk
        (fun p q : ZMod k × ZMod k =>
          Nonempty (QuaternionAlgebra (ZMod k) p.1 0 p.2 ≃+*
            QuaternionAlgebra (ZMod k) q.1 0 q.2))
        ⟨fun _ => ⟨RingEquiv.refl _⟩,
         fun ⟨e⟩ => ⟨e.symm⟩,
         fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩))
    N (m * n) = N m * N n := by
  sorry

/-- **Theorem 5 / Theorem A (`arXiv:2612.46262`)**: For `k ≥ 2`, two generalized quaternion rings
`H(c, d)` and `H(a, b)` over `ZMod (2^k)` are ring-isomorphic if and only if the associated ternary
quadratic forms `⟨a, b, -a*b⟩` and `⟨c, d, -c*d⟩` are isometric over `ZMod (2^k)`. -/
theorem QuaternionRingsZn.thm_isometry_criterion
    (k : ℕ) (hk : 2 ≤ k) (a b c d : ZMod (2 ^ k)) :
    Nonempty (QuaternionAlgebra (ZMod (2 ^ k)) c 0 d ≃+*
      QuaternionAlgebra (ZMod (2 ^ k)) a 0 b) ↔
    ∃ M : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k)), IsUnit M.det ∧
      ∀ ξ : Fin 3 → ZMod (2 ^ k),
        let y := M.mulVec ξ
        a * y 0 ^ 2 + b * y 1 ^ 2 - a * b * y 2 ^ 2 =
          c * ξ 0 ^ 2 + d * ξ 1 ^ 2 - c * d * ξ 2 ^ 2 := by
  sorry

/-- **Theorem 14 / Theorem C + Remark 3 + Proposition 13 (`arXiv:2612.46262`)**:
Exact values of `N(2^k)` for every `k : ℕ`: `1, 1, 7, 16, 32, 56, 90, 138` for `k = 0, ..., 7`,
the closed formula `N(2^k) = 8 k^2 - 60 k + 166` (written `8 * k ^ 2 + 166 - 60 * k` in `ℕ`),
and the recurrence `N(2^(k+1)) = N(2^k) + 16 k - 52` for all `k ≥ 7`. -/
theorem QuaternionRingsZn.thm_two_pow :
    let N : ℕ → ℕ := fun k =>
      Nat.card (Quotient (Setoid.mk
        (fun p q : ZMod k × ZMod k =>
          Nonempty (QuaternionAlgebra (ZMod k) p.1 0 p.2 ≃+*
            QuaternionAlgebra (ZMod k) q.1 0 q.2))
        ⟨fun _ => ⟨RingEquiv.refl _⟩,
         fun ⟨e⟩ => ⟨e.symm⟩,
         fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩))
    N 1 = 1 ∧ N 2 = 1 ∧ N 4 = 7 ∧ N 8 = 16 ∧ N 16 = 32 ∧ N 32 = 56 ∧ N 64 = 90 ∧ N 128 = 138 ∧
    (∀ k : ℕ, 7 ≤ k → N (2 ^ k) = 8 * k ^ 2 + 166 - 60 * k) ∧
    (∀ k : ℕ, 7 ≤ k → N (2 ^ (k + 1)) = N (2 ^ k) + 16 * k - 52) := by
  sorry

/-- **Odd prime powers (`[GMO18]`, proved self-contained)**: For every odd prime `p` and `e ≥ 1`,
`N(p^e) = 2 e^2 + 2`. -/
theorem QuaternionRingsZn.thm_odd_prime_pow
    (p e : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    let N : ℕ → ℕ := fun k =>
      Nat.card (Quotient (Setoid.mk
        (fun p q : ZMod k × ZMod k =>
          Nonempty (QuaternionAlgebra (ZMod k) p.1 0 p.2 ≃+*
            QuaternionAlgebra (ZMod k) q.1 0 q.2))
        ⟨fun _ => ⟨RingEquiv.refl _⟩,
         fun ⟨e⟩ => ⟨e.symm⟩,
         fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩))
    N (p ^ e) = 2 * e ^ 2 + 2 := by
  sorry

/-- **Theorem 1 / Main Theorem (`arXiv:2612.46262`)**: For every positive integer `n ≥ 1`,
writing `n = 2^k * ∏ p_i^{e_i}` with `p_i` odd primes,
`N(n) = N(2^k) * ∏_i (2 e_i^2 + 2)` with the exact closed formula for `N(2^k)`. -/
theorem QuaternionRingsZn.thm_main
    (n : ℕ) (hn : 1 ≤ n) :
    let N : ℕ → ℕ := fun k =>
      Nat.card (Quotient (Setoid.mk
        (fun p q : ZMod k × ZMod k =>
          Nonempty (QuaternionAlgebra (ZMod k) p.1 0 p.2 ≃+*
            QuaternionAlgebra (ZMod k) q.1 0 q.2))
        ⟨fun _ => ⟨RingEquiv.refl _⟩,
         fun ⟨e⟩ => ⟨e.symm⟩,
         fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩))
    let N2 : ℕ → ℕ := fun k =>
      match k with
      | 0 => 1
      | 1 => 1
      | 2 => 7
      | 3 => 16
      | 4 => 32
      | 5 => 56
      | 6 => 90
      | k => 8 * k ^ 2 + 166 - 60 * k
    N n = N2 (n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (2 * (n.factorization p) ^ 2 + 2) := by
  sorry

end
