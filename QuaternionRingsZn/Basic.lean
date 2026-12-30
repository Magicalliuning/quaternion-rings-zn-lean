module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

public section

namespace QuaternionRingsZn

/-!
# Basic definitions, multiplicativity, and the ternary quadratic form isometry criterion

Implements Sections 1–3 of `arXiv:2612.46262` (Fortuny Ayuso, Grau Ribas, Oller-Marcén,
Sánchez Galán) in pure Mathlib, with the reduction lemma and Theorem A proved uniformly for
`ZMod (p ^ k)` (both `p = 2, k ≥ 2` and odd prime `p, k ≥ 1`).
-/

/-- Ring isomorphism equivalence relation on parameter pairs `(a, b) : ZMod n × ZMod n`. -/
@[expose] def quatSetoid (n : ℕ) : Setoid (ZMod n × ZMod n) :=
  Setoid.mk
    (fun p q : ZMod n × ZMod n =>
      Nonempty (QuaternionAlgebra (ZMod n) p.1 0 p.2 ≃+*
        QuaternionAlgebra (ZMod n) q.1 0 q.2))
    ⟨fun _ => ⟨RingEquiv.refl _⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩⟩

/-- The number `N(n)` of ring isomorphism classes of generalized quaternion rings `H(a, b)`
over `ZMod n`. -/
@[expose] noncomputable def N (n : ℕ) : ℕ :=
  Nat.card (Quotient (quatSetoid n))

/-- The closed-form sequence `N(2^k)` from Theorem 1 of `arXiv:2612.46262`. -/
@[expose] def N2 (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | 3 => 16
  | 4 => 32
  | 5 => 56
  | 6 => 90
  | k => 8 * k ^ 2 + 166 - 60 * k

/-- Associated ternary quadratic form `Q_{a,b}(x) = a x_0^2 + b x_1^2 - a b x_2^2`. -/
@[expose] def QForm {R : Type*} [CommRing R] (a b : R) (x : Fin 3 → R) : R :=
  a * x 0 ^ 2 + b * x 1 ^ 2 - a * b * x 2 ^ 2

/-- Associated symmetric bilinear form `B_{a,b}(x, y) = a x_0 y_0 + b x_1 y_1 - a b x_2 y_2`. -/
@[expose] def BForm {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) : R :=
  a * x 0 * y 0 + b * x 1 * y 1 - a * b * x 2 * y 2

/-- Auxiliary quadratic form `Q*_{a,b}(w) = -b w_0^2 - a w_1^2 + w_2^2`. -/
@[expose] def QStar {R : Type*} [CommRing R] (a b : R) (w : Fin 3 → R) : R :=
  -b * w 0 ^ 2 - a * w 1 ^ 2 + w 2 ^ 2

/-- Cross product in `R^3`. -/
@[expose] def cross3 {R : Type*} [CommRing R] (x y : Fin 3 → R) : Fin 3 → R :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Diagonal linear map `D = diag(-b, -a, 1)`. -/
@[expose] def diagD {R : Type*} [CommRing R] (a b : R) (w : Fin 3 → R) : Fin 3 → R :=
  ![-b * w 0, -a * w 1, w 2]

/-- Embed `x : Fin 3 → R` as a pure quaternion `x_0 i + x_1 j + x_2 k`. -/
@[expose] def pureQuat {R : Type*} [CommRing R] (a b : R) (x : Fin 3 → R) :
    QuaternionAlgebra R a 0 b :=
  ⟨0, x 0, x 1, x 2⟩

/-- Isometry between the ternary forms `Q_{a,b}` and `Q_{c,d}` over `R`. -/
@[expose] def Isometric {R : Type*} [CommRing R] (a b c d : R) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) R, IsUnit M.det ∧
    ∀ ξ : Fin 3 → R, QForm a b (M.mulVec ξ) = QForm c d ξ

lemma Isometric.refl {R : Type*} [CommRing R] (a b : R) : Isometric a b a b :=
  ⟨1, by simp, fun ξ => by simp⟩

lemma Isometric.trans {R : Type*} [CommRing R] {a b c d e f : R}
    (h1 : Isometric a b c d) (h2 : Isometric c d e f) : Isometric a b e f := by
  rcases h1 with ⟨M1, hM1, hQ1⟩
  rcases h2 with ⟨M2, hM2, hQ2⟩
  refine ⟨M1 * M2, ?_, fun ξ => ?_⟩
  · rw [Matrix.det_mul]; exact hM1.mul hM2
  · rw [← Matrix.mulVec_mulVec, hQ1, hQ2]

lemma vecTail_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    Matrix.vecTail (Matrix.vecCons a v) = v := rfl

lemma vecHead_cons {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    Matrix.vecHead (Matrix.vecCons a v) = a := rfl

lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩

lemma matrix_inv_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (M : Matrix n n R) (hM : IsUnit M.det) :
    ∃ Minv : Matrix n n R, M * Minv = 1 ∧ Minv * M = 1 ∧ IsUnit Minv.det := by
  rcases hM with ⟨u, hu⟩
  let Minv : Matrix n n R := ((u⁻¹ : Rˣ) : R) • M.adjugate
  have hMM : M * Minv = 1 := by
    simp only [Minv, Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul, Units.inv_mul, one_smul]
  have hMM' : Minv * M = 1 := by
    simp only [Minv, Matrix.smul_mul, Matrix.adjugate_mul, ← hu, smul_smul, Units.inv_mul, one_smul]
  have hdet : IsUnit Minv.det := by
    have h1 : Minv.det * M.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hMM, Matrix.det_one]
    have h2 : M.det * Minv.det = 1 := by rw [← Matrix.det_mul, hMM, Matrix.det_one]
    exact ⟨⟨Minv.det, M.det, h1, h2⟩, rfl⟩
  exact ⟨Minv, hMM, hMM', hdet⟩

lemma Isometric.symm {R : Type*} [CommRing R] {a b c d : R}
    (h : Isometric a b c d) : Isometric c d a b := by
  rcases h with ⟨M, hM, hQ⟩
  obtain ⟨Minv, hMM, _, hdet⟩ := matrix_inv_of_isUnit_det M hM
  refine ⟨Minv, hdet, fun ξ => ?_⟩
  have hinv : M.mulVec (Minv.mulVec ξ) = ξ := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  rw [← hQ (Minv.mulVec ξ), hinv]

/-! ### Pure quaternion identities -/

lemma QForm_add {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    QForm a b (x + y) = QForm a b x + QForm a b y + 2 * BForm a b x y := by
  simp only [QForm, BForm, Pi.add_apply]
  ring

lemma QForm_smul {R : Type*} [CommRing R] (a b r : R) (x : Fin 3 → R) :
    QForm a b (r • x) = r ^ 2 * QForm a b x := by
  simp only [QForm, Pi.smul_apply, smul_eq_mul]
  ring

lemma BForm_symm {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    BForm a b x y = BForm a b y x := by
  simp only [BForm]; ring

lemma BForm_add_left {R : Type*} [CommRing R] (a b : R) (x y z : Fin 3 → R) :
    BForm a b (x + y) z = BForm a b x z + BForm a b y z := by
  simp only [BForm, Pi.add_apply]; ring

lemma BForm_add_right {R : Type*} [CommRing R] (a b : R) (x y z : Fin 3 → R) :
    BForm a b x (y + z) = BForm a b x y + BForm a b x z := by
  simp only [BForm, Pi.add_apply]; ring

lemma BForm_smul_left {R : Type*} [CommRing R] (a b r : R) (x y : Fin 3 → R) :
    BForm a b (r • x) y = r * BForm a b x y := by
  simp only [BForm, Pi.smul_apply, smul_eq_mul]; ring

lemma BForm_smul_right {R : Type*} [CommRing R] (a b r : R) (x y : Fin 3 → R) :
    BForm a b x (r • y) = r * BForm a b x y := by
  simp only [BForm, Pi.smul_apply, smul_eq_mul]; ring

lemma BForm_self {R : Type*} [CommRing R] (a b : R) (x : Fin 3 → R) :
    BForm a b x x = QForm a b x := by
  simp only [BForm, QForm]; ring

lemma lagrange_QStar {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    QForm a b x * QForm a b y - BForm a b x y ^ 2 = a * b * QStar a b (cross3 x y) := by
  simp only [QForm, BForm, QStar, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, vecTail_cons, vecHead_cons]
  ring

lemma pureQuat_mul {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    pureQuat a b x * pureQuat a b y =
      ⟨BForm a b x y, (diagD a b (cross3 x y)) 0, (diagD a b (cross3 x y)) 1,
        (diagD a b (cross3 x y)) 2⟩ := by
  ext <;> simp [pureQuat, BForm, diagD, cross3] <;> ring

lemma pureQuat_sq {R : Type*} [CommRing R] (a b : R) (x : Fin 3 → R) :
    pureQuat a b x * pureQuat a b x = ⟨QForm a b x, 0, 0, 0⟩ := by
  ext <;> simp [pureQuat, QForm] <;> ring

lemma pureQuat_anticomm {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    pureQuat a b x * pureQuat a b y + pureQuat a b y * pureQuat a b x =
      ⟨2 * BForm a b x y, 0, 0, 0⟩ := by
  ext <;> simp [pureQuat, BForm] <;> ring

lemma det_cols_diagD_cross3 {R : Type*} [CommRing R] (a b : R) (x y : Fin 3 → R) :
    (Matrix.of fun i j : Fin 3 =>
      ![x, y, diagD a b (cross3 x y)] j i).det = QStar a b (cross3 x y) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    vecTail_cons, vecHead_cons, diagD, cross3, QStar]
  ring

/-! ### Multiplicativity (`Lemma 2`) -/

/-- Functoriality of `QuaternionAlgebra R a 0 b` along ring isomorphisms `R ≃+* S`. -/
def quatRingEquivOfRingEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a b : R) :
    QuaternionAlgebra R a 0 b ≃+* QuaternionAlgebra S (e a) 0 (e b) where
  toFun q := ⟨e q.re, e q.imI, e q.imJ, e q.imK⟩
  invFun q := ⟨e.symm q.re, e.symm q.imI, e.symm q.imJ, e.symm q.imK⟩
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by ext <;> simp
  map_mul' p q := by
    ext <;> simp [map_add, map_sub, map_mul]

/-- Product decomposition of `QuaternionAlgebra` over a product of commutative rings. -/
def quatProdEquiv {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (a₁ b₁ : R₁) (a₂ b₂ : R₂) :
    QuaternionAlgebra (R₁ × R₂) (a₁, a₂) 0 (b₁, b₂) ≃+*
      QuaternionAlgebra R₁ a₁ 0 b₁ × QuaternionAlgebra R₂ a₂ 0 b₂ where
  toFun q := (⟨q.re.1, q.imI.1, q.imJ.1, q.imK.1⟩, ⟨q.re.2, q.imI.2, q.imJ.2, q.imK.2⟩)
  invFun pq := ⟨(pq.1.re, pq.2.re), (pq.1.imI, pq.2.imI), (pq.1.imJ, pq.2.imJ), (pq.1.imK, pq.2.imK)⟩
  left_inv q := by ext <;> rfl
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    ext <;> rfl
  map_add' p q := by
    apply Prod.ext <;> ext <;> rfl
  map_mul' p q := by
    apply Prod.ext <;> ext <;> simp

private lemma ringEquiv_prod_split {m n : ℕ} (hcop : Nat.Coprime m n)
    {A₁ A₂ B₁ B₂ : Type} [Ring A₁] [Ring A₂] [Ring B₁] [Ring B₂]
    (hmA : ∀ x : A₁, (m : A₁) * x = 0) (hnA : ∀ x : A₂, (n : A₂) * x = 0)
    (hmB : ∀ x : B₁, (m : B₁) * x = 0) (hnB : ∀ x : B₂, (n : B₂) * x = 0)
    (e : A₁ × A₂ ≃+* B₁ × B₂) :
    Nonempty (A₁ ≃+* B₁) ∧ Nonempty (A₂ ≃+* B₂) := by
  have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  have hkill_n : ∀ {R : Type} [Ring R], (∀ x : R, (n : R) * x = 0) →
      ∀ x : R, (m : R) * x = 0 → x = 0 := by
    intro R _ hnR x hmx
    have h1 : (((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n : ℤ) : R) * x = x := by
      rw [hbez, Int.cast_one, one_mul]
    rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      add_mul, mul_assoc, mul_assoc]
    have hc1 : (m : R) * (Nat.gcdA m n : R) = (Nat.gcdA m n : R) * (m : R) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.cast_mul, Int.cast_natCast]
    have hc2 : (n : R) * (Nat.gcdB m n : R) = (Nat.gcdB m n : R) * (n : R) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, hc1, mul_assoc, hmx, mul_zero, ← mul_assoc, hc2, mul_assoc, hnR x,
      mul_zero, add_zero]
  have hkill_m : ∀ {R : Type} [Ring R], (∀ x : R, (m : R) * x = 0) →
      ∀ x : R, (n : R) * x = 0 → x = 0 := by
    intro R _ hmR x hnx
    have h1 : (((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n : ℤ) : R) * x = x := by
      rw [hbez, Int.cast_one, one_mul]
    rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      add_mul, mul_assoc, mul_assoc]
    have hc1 : (m : R) * (Nat.gcdA m n : R) = (Nat.gcdA m n : R) * (m : R) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.cast_mul, Int.cast_natCast]
    have hc2 : (n : R) * (Nat.gcdB m n : R) = (Nat.gcdB m n : R) * (n : R) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, mul_comm, Int.cast_mul, Int.cast_natCast]
    rw [← mul_assoc, hc1, mul_assoc, hmR x, mul_zero, ← mul_assoc, hc2, mul_assoc, hnx,
      mul_zero, add_zero]
  have he12 : ∀ x : A₁, (e (x, 0)).2 = 0 := by
    intro x
    apply hkill_n hnB
    have h0 : e (((m : A₁ × A₂) * (x, 0))) = 0 := by
      have : (m : A₁ × A₂) * (x, 0) = 0 := by
        apply Prod.ext
        · change (m : A₁) * x = 0; exact hmA x
        · simp
      rw [this, map_zero]
    rw [map_mul, map_natCast] at h0
    exact congrArg Prod.snd h0
  have he21 : ∀ x : A₂, (e (0, x)).1 = 0 := by
    intro x
    apply hkill_m hmB
    have h0 : e (((n : A₁ × A₂) * (0, x))) = 0 := by
      have : (n : A₁ × A₂) * (0, x) = 0 := by
        apply Prod.ext
        · simp
        · change (n : A₂) * x = 0; exact hnA x
      rw [this, map_zero]
    rw [map_mul, map_natCast] at h0
    exact congrArg Prod.fst h0
  have hs12 : ∀ y : B₁, (e.symm (y, 0)).2 = 0 := by
    intro y
    apply hkill_n hnA
    have h0 : e.symm (((m : B₁ × B₂) * (y, 0))) = 0 := by
      have : (m : B₁ × B₂) * (y, 0) = 0 := by
        apply Prod.ext
        · change (m : B₁) * y = 0; exact hmB y
        · simp
      rw [this, map_zero]
    rw [map_mul, map_natCast] at h0
    exact congrArg Prod.snd h0
  have hs21 : ∀ y : B₂, (e.symm (0, y)).1 = 0 := by
    intro y
    apply hkill_m hmA
    have h0 : e.symm (((n : B₁ × B₂) * (0, y))) = 0 := by
      have : (n : B₁ × B₂) * (0, y) = 0 := by
        apply Prod.ext
        · simp
        · change (n : B₂) * y = 0; exact hnB y
      rw [this, map_zero]
    rw [map_mul, map_natCast] at h0
    exact congrArg Prod.fst h0
  have he_eq1 : ∀ x : A₁, e (x, 0) = ((e (x, 0)).1, 0) := fun x => Prod.ext rfl (he12 x)
  have he_eq2 : ∀ x : A₂, e (0, x) = (0, (e (0, x)).2) := fun x => Prod.ext (he21 x) rfl
  have hs_eq1 : ∀ y : B₁, e.symm (y, 0) = ((e.symm (y, 0)).1, 0) := fun y => Prod.ext rfl (hs12 y)
  have hs_eq2 : ∀ y : B₂, e.symm (0, y) = (0, (e.symm (0, y)).2) := fun y => Prod.ext (hs21 y) rfl
  refine ⟨⟨{
    toFun := fun x => (e (x, 0)).1
    invFun := fun y => (e.symm (y, 0)).1
    left_inv := fun x => by
      have := congrArg Prod.fst (e.symm_apply_apply (x, 0))
      rw [he_eq1 x] at this
      exact this
    right_inv := fun y => by
      have := congrArg Prod.fst (e.apply_symm_apply (y, 0))
      rw [hs_eq1 y] at this
      exact this
    map_add' := fun x y => by
      have h : ((x + y : A₁), (0 : A₂)) = (x, 0) + (y, 0) := by ext <;> simp
      rw [h, map_add]; rfl
    map_mul' := fun x y => by
      have h : ((x * y : A₁), (0 : A₂)) = (x, 0) * (y, 0) := by ext <;> simp
      rw [h, map_mul]; rfl
  }⟩, ⟨{
    toFun := fun x => (e (0, x)).2
    invFun := fun y => (e.symm (0, y)).2
    left_inv := fun x => by
      have := congrArg Prod.snd (e.symm_apply_apply (0, x))
      rw [he_eq2 x] at this
      exact this
    right_inv := fun y => by
      have := congrArg Prod.snd (e.apply_symm_apply (0, y))
      rw [hs_eq2 y] at this
      exact this
    map_add' := fun x y => by
      have h : ((0 : A₁), (x + y : A₂)) = (0, x) + (0, y) := by ext <;> simp
      rw [h, map_add]; rfl
    map_mul' := fun x y => by
      have h : ((0 : A₁), (x * y : A₂)) = (0, x) * (0, y) := by ext <;> simp
      rw [h, map_mul]; rfl
  }⟩⟩

private lemma quat_zmod_char_zero (k : ℕ) (a b : ZMod k)
    (q : QuaternionAlgebra (ZMod k) a 0 b) :
    (k : QuaternionAlgebra (ZMod k) a 0 b) * q = 0 := by
  have hk : (k : ZMod k) = 0 := ZMod.natCast_self k
  have hq : ∀ t : ℕ, (t : QuaternionAlgebra (ZMod k) a 0 b) = ⟨(t : ZMod k), 0, 0, 0⟩ := by
    intro t
    induction t with
    | zero => ext <;> simp
    | succ t ih =>
      push_cast
      rw [ih]
      ext <;> simp
  rw [hq k, hk]
  ext <;> simp

/-- **Lemma 2 (`arXiv:2612.46262`)**: `N(m * n) = N(m) * N(n)` for coprime `m, n ≥ 1`. -/
theorem thm_multiplicative_proof
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hcop : Nat.Coprime m n) :
    N (m * n) = N m * N n := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  let crt : ZMod (m * n) ≃+* ZMod m × ZMod n := ZMod.chineseRemainder hcop
  have hdecomp : ∀ a b : ZMod (m * n),
      QuaternionAlgebra (ZMod (m * n)) a 0 b ≃+*
        QuaternionAlgebra (ZMod m) (crt a).1 0 (crt b).1 ×
        QuaternionAlgebra (ZMod n) (crt a).2 0 (crt b).2 := fun a b =>
    (quatRingEquivOfRingEquiv crt a b).trans (quatProdEquiv (crt a).1 (crt b).1 (crt a).2 (crt b).2)
  have hiff : ∀ p q : ZMod (m * n) × ZMod (m * n),
      (quatSetoid (m * n)).r p q ↔
        (quatSetoid m).r ((crt p.1).1, (crt p.2).1) ((crt q.1).1, (crt q.2).1) ∧
        (quatSetoid n).r ((crt p.1).2, (crt p.2).2) ((crt q.1).2, (crt q.2).2) := by
    intro p q
    constructor
    · rintro ⟨e⟩
      let eProd := (hdecomp p.1 p.2).symm.trans (e.trans (hdecomp q.1 q.2))
      exact ringEquiv_prod_split hcop
        (quat_zmod_char_zero m _ _) (quat_zmod_char_zero n _ _)
        (quat_zmod_char_zero m _ _) (quat_zmod_char_zero n _ _) eProd
    · rintro ⟨⟨e1⟩, ⟨e2⟩⟩
      exact ⟨(hdecomp p.1 p.2).trans ((RingEquiv.prodCongr e1 e2).trans (hdecomp q.1 q.2).symm)⟩
  let toPair : Quotient (quatSetoid (m * n)) → Quotient (quatSetoid m) × Quotient (quatSetoid n) :=
    Quotient.lift
      (fun p => (Quotient.mk (quatSetoid m) ((crt p.1).1, (crt p.2).1),
                 Quotient.mk (quatSetoid n) ((crt p.1).2, (crt p.2).2)))
      (fun p q h => by
        have ⟨h1, h2⟩ := (hiff p q).mp h
        exact Prod.ext (Quotient.sound h1) (Quotient.sound h2))
  let fromPair : Quotient (quatSetoid m) × Quotient (quatSetoid n) → Quotient (quatSetoid (m * n)) :=
    fun pq => Quotient.liftOn₂ pq.1 pq.2
      (fun pm pn => Quotient.mk (quatSetoid (m * n)) (crt.symm (pm.1, pn.1), crt.symm (pm.2, pn.2)))
      (fun pm1 pn1 pm2 pn2 h1 h2 => by
        apply Quotient.sound
        change (quatSetoid (m * n)).r _ _
        rw [hiff]
        simpa using And.intro h1 h2)
  have hequiv : Quotient (quatSetoid (m * n)) ≃ Quotient (quatSetoid m) × Quotient (quatSetoid n) :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun x => Quotient.inductionOn x fun p => by
        change Quotient.mk (quatSetoid (m * n)) _ = Quotient.mk (quatSetoid (m * n)) p
        apply Quotient.sound
        change (quatSetoid (m * n)).r _ _
        rw [hiff]
        simp
      right_inv := fun pq => by
        rcases pq with ⟨x, y⟩
        refine Quotient.inductionOn₂ x y fun pm pn => ?_
        apply Prod.ext <;> (change Quotient.mk _ _ = Quotient.mk _ _; simp) }
  unfold N
  rw [Nat.card_congr hequiv, Nat.card_prod]

/-! ### Small base cases `N 1 = 1` and `N 2 = 1` (`Remark 3`) -/

theorem N_one : N 1 = 1 := by
  unfold N
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Quotient.inductionOn₂ x y fun p q => by
    have hpq : p = q := Subsingleton.elim p q
    rw [hpq]⟩, ⟨Quotient.mk _ (0, 0)⟩⟩

theorem N_two : N 2 = 1 := by
  unfold N
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h0 : ∀ p : ZMod 2 × ZMod 2, (quatSetoid 2).r p (0, 0) := by
    intro ⟨a, b⟩
    rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
    · exact ⟨RingEquiv.refl _⟩
    · refine ⟨{
        toFun := fun q => ⟨q.re + q.imJ, q.imI + q.imK, q.imJ, q.imK⟩
        invFun := fun q => ⟨q.re + q.imJ, q.imI + q.imK, q.imJ, q.imK⟩
        left_inv := fun q => by
          ext
          · dsimp only; linear_combination q.imJ * h2
          · dsimp only; linear_combination q.imK * h2
          · rfl
          · rfl
        right_inv := fun q => by
          ext
          · dsimp only; linear_combination q.imJ * h2
          · dsimp only; linear_combination q.imK * h2
          · rfl
          · rfl
        map_add' := fun p q => by ext <;> simp <;> ring
        map_mul' := fun p q => by
          ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, mul_zero,
            one_mul, mul_one, add_zero, sub_zero]
          · ring
          · linear_combination (-(p.imJ * q.imI) - p.imJ * q.imK) * h2
          · linear_combination (-(p.imJ * q.imJ)) * h2
          · linear_combination (-(p.imK * q.imJ)) * h2
      }⟩
    · refine ⟨{
        toFun := fun q => ⟨q.re + q.imI, q.imI, q.imJ + q.imK, q.imK⟩
        invFun := fun q => ⟨q.re + q.imI, q.imI, q.imJ + q.imK, q.imK⟩
        left_inv := fun q => by
          ext
          · dsimp only; linear_combination q.imI * h2
          · rfl
          · dsimp only; linear_combination q.imK * h2
          · rfl
        right_inv := fun q => by
          ext
          · dsimp only; linear_combination q.imI * h2
          · rfl
          · dsimp only; linear_combination q.imK * h2
          · rfl
        map_add' := fun p q => by ext <;> simp <;> ring
        map_mul' := fun p q => by
          ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, mul_zero,
            one_mul, add_zero, sub_zero]
          · ring
          · linear_combination (-(p.imI * q.imI)) * h2
          · linear_combination (-(p.imK * q.imI) - p.imJ * q.imI) * h2
          · linear_combination (-(p.imI * q.imK)) * h2
      }⟩
    · refine ⟨{
        toFun := fun q => ⟨q.re + q.imI + q.imJ + q.imK, q.imI + q.imK, q.imJ + q.imK, q.imK⟩
        invFun := fun q => ⟨q.re + q.imI + q.imJ + q.imK, q.imI + q.imK, q.imJ + q.imK, q.imK⟩
        left_inv := fun q => by
          ext
          · dsimp only; linear_combination (q.imI + q.imJ + 2 * q.imK) * h2
          · dsimp only; linear_combination q.imK * h2
          · dsimp only; linear_combination q.imK * h2
          · rfl
        right_inv := fun q => by
          ext
          · dsimp only; linear_combination (q.imI + q.imJ + 2 * q.imK) * h2
          · dsimp only; linear_combination q.imK * h2
          · dsimp only; linear_combination q.imK * h2
          · rfl
        map_add' := fun p q => by ext <;> simp <;> ring
        map_mul' := fun p q => by
          ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
            QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, mul_zero,
            one_mul, mul_one, add_zero, sub_zero]
          · linear_combination (-(p.imK * q.imK) - p.imJ * q.imK - p.imK * q.imI -
              p.imJ * q.imI) * h2
          · linear_combination (-(p.imI * q.imI) - p.imI * q.imK - p.imJ * q.imI -
              p.imJ * q.imK - p.imK * q.imI - p.imK * q.imK) * h2
          · linear_combination (-(p.imJ * q.imJ) - p.imJ * q.imK - p.imK * q.imJ -
              p.imK * q.imK - p.imJ * q.imI - p.imK * q.imI) * h2
          · linear_combination (-(p.imI * q.imK) - p.imK * q.imJ - p.imK * q.imK) * h2
      }⟩
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Quotient.inductionOn₂ x y fun p q =>
    Quotient.sound ((quatSetoid 2).trans (h0 p) ((quatSetoid 2).symm (h0 q)))⟩,
    ⟨Quotient.mk _ (0, 0)⟩⟩

/-! ### Reduction Lemma & Theorem A over `ZMod (p ^ k)` (`p` prime, `p = 2 → 2 ≤ k`) -/

/-- Ring homomorphism `ZMod (p ^ k) →+* ZMod p` for `1 ≤ k`. -/
@[expose] def modPHom (p k : ℕ) (hk : 1 ≤ k) : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)

lemma isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ modPHom p k hk x ≠ 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]
  unfold modPHom
  rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]

lemma two_mul_eq_zero_imp {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (h2k : p = 2 → 2 ≤ k)
    {x : ZMod (p ^ k)} (hx : 2 * x = 0) :
    x ^ 2 = 0 ∧ modPHom p k hk x = 0 := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hk2 : 2 ≤ k := h2k rfl
    have hval : 2 ^ k ∣ 2 * x.val := by
      have hcast : ((2 * x.val : ℕ) : ZMod (2 ^ k)) = 0 := by
        simpa [ZMod.natCast_zmod_val] using hx
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hd : 2 ^ (k - 1) ∣ x.val := by
      have hk1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have hval' : 2 * 2 ^ (k - 1) ∣ 2 * x.val := by rwa [← hk1]
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hval'
    constructor
    · have hsq : 2 ^ k ∣ x.val ^ 2 := by
        rcases hd with ⟨q, hq⟩
        rw [hq, mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) _
      have hcast : ((x.val ^ 2 : ℕ) : ZMod (2 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
      simpa [ZMod.natCast_zmod_val] using hcast
    · have h2dvd : 2 ∣ x.val := dvd_trans (dvd_pow_self 2 (by omega : k - 1 ≠ 0)) hd
      unfold modPHom
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
      exact h2dvd
  · have h2u : IsUnit (2 : ZMod (p ^ k)) := by
      rw [isUnit_zmod_prime_pow_iff hp hk]
      unfold modPHom
      rw [map_ofNat]
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge := hp.two_le
      omega
    have hx0 : x = 0 := h2u.mul_right_eq_zero.mp hx
    subst hx0
    exact ⟨by simp, by simp⟩

/-- Build a `RingHom` `H(c, d) →+* H(a, b)` from pure vectors `x, y` satisfying `Q(x)=c`,
`Q(y)=d`, `2 B(x,y) = 0`. -/
def quatHomOfPure {R : Type*} [CommRing R] {a b c d : R}
    (x y : Fin 3 → R) (hx : QForm a b x = c) (hy : QForm a b y = d)
    (hxy : 2 * BForm a b x y = 0) :
    QuaternionAlgebra R c 0 d →+* QuaternionAlgebra R a 0 b :=
  let X := pureQuat a b x
  let Y := pureQuat a b y
  let sc : R → QuaternionAlgebra R a 0 b := fun r => ⟨r, 0, 0, 0⟩
  have hsc_comm : ∀ (r : R) (q : QuaternionAlgebra R a 0 b), sc r * q = q * sc r := by
    intro r q; ext <;> simp [sc] <;> ring
  have hsc_mul : ∀ r s : R, sc (r * s) = sc r * sc s := by
    intro r s; ext <;> simp [sc]
  have hsc_add : ∀ r s : R, sc (r + s) = sc r + sc s := by
    intro r s; ext <;> simp [sc]
  have hX2 : X * X = sc c := by rw [pureQuat_sq, hx]
  have hY2 : Y * Y = sc d := by rw [pureQuat_sq, hy]
  have hYX : Y * X = -(X * Y) := by
    have h := pureQuat_anticomm a b x y
    rw [hxy] at h
    have h0 : X * Y + Y * X = 0 := by
      rw [show (0 : QuaternionAlgebra R a 0 b) = ⟨0, 0, 0, 0⟩ by ext <;> rfl]
      exact h
    exact eq_neg_of_add_eq_zero_right h0
  { toFun := fun q => sc q.re + sc q.imI * X + sc q.imJ * Y + sc q.imK * (X * Y)
    map_one' := by
      show sc 1 + sc 0 * X + sc 0 * Y + sc 0 * (X * Y) = 1
      ext <;> simp [sc]
    map_zero' := by
      show sc 0 + sc 0 * X + sc 0 * Y + sc 0 * (X * Y) = 0
      ext <;> simp [sc]
    map_add' := fun p q => by
      dsimp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]
      simp only [hsc_add, add_mul]
      abel
    map_mul' := fun p q => by
      have hX_XY : X * (X * Y) = sc c * Y := by rw [← mul_assoc, hX2]
      have hXY_X : (X * Y) * X = -(sc c * Y) := by
        rw [mul_assoc, hYX, mul_neg, ← mul_assoc, hX2]
      have hXY_Y : (X * Y) * Y = sc d * X := by
        rw [mul_assoc, hY2, hsc_comm]
      have hY_XY : Y * (X * Y) = -(sc d * X) := by
        rw [← mul_assoc, hYX, neg_mul, mul_assoc, hY2, hsc_comm]
      have hXY_XY : (X * Y) * (X * Y) = -(sc (c * d)) := by
        calc (X * Y) * (X * Y) = X * (Y * (X * Y)) := by rw [mul_assoc]
          _ = X * (-(sc d * X)) := by rw [hY_XY]
          _ = -(sc d * (X * X)) := by rw [mul_neg, ← mul_assoc, ← hsc_comm d X, mul_assoc]
          _ = -(sc d * sc c) := by rw [hX2]
          _ = -(sc (c * d)) := by rw [← hsc_mul, mul_comm]
      have hsc_neg : ∀ r : R, sc (-r) = -sc r := by intro r; ext <;> simp [sc]
      have hbasis : ∀ (r s : R) (A B : QuaternionAlgebra R a 0 b),
          (sc r * A) * (sc s * B) = sc (r * s) * (A * B) := by
        intro r s A B
        rw [mul_assoc, ← mul_assoc A, ← hsc_comm s A, mul_assoc, ← mul_assoc (sc r),
          ← hsc_mul]
      have hLsc : ∀ (r s : R) (B : QuaternionAlgebra R a 0 b),
          sc r * (sc s * B) = sc (r * s) * B := by
        intro r s B; rw [← mul_assoc, ← hsc_mul]
      have hRsc : ∀ (r s : R) (A : QuaternionAlgebra R a 0 b),
          (sc r * A) * sc s = sc (r * s) * A := by
        intro r s A; rw [mul_assoc, ← hsc_comm s A, ← mul_assoc, ← hsc_mul]
      dsimp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
      simp only [zero_mul, add_zero]
      have hRHS :
          (sc p.re + sc p.imI * X + sc p.imJ * Y + sc p.imK * (X * Y)) *
          (sc q.re + sc q.imI * X + sc q.imJ * Y + sc q.imK * (X * Y)) =
          sc (p.re * q.re + c * p.imI * q.imI + d * p.imJ * q.imJ - c * d * p.imK * q.imK) +
          sc (p.re * q.imI + p.imI * q.re - d * p.imJ * q.imK + d * p.imK * q.imJ) * X +
          sc (p.re * q.imJ + c * p.imI * q.imK + p.imJ * q.re - c * p.imK * q.imI) * Y +
          sc (p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re) * (X * Y) := by
        simp only [add_mul, mul_add]
        rw [← hsc_mul p.re q.re, hLsc p.re q.imI X, hLsc p.re q.imJ Y, hLsc p.re q.imK (X * Y),
          hRsc p.imI q.re X, hbasis p.imI q.imI X X, hbasis p.imI q.imJ X Y,
          hbasis p.imI q.imK X (X * Y),
          hRsc p.imJ q.re Y, hbasis p.imJ q.imI Y X, hbasis p.imJ q.imJ Y Y,
          hbasis p.imJ q.imK Y (X * Y),
          hRsc p.imK q.re (X * Y), hbasis p.imK q.imI (X * Y) X, hbasis p.imK q.imJ (X * Y) Y,
          hbasis p.imK q.imK (X * Y) (X * Y)]
        rw [hX2, hY2, hYX, hX_XY, hXY_X, hXY_Y, hY_XY, hXY_XY]
        simp only [mul_neg, hLsc, ← hsc_mul]
        have heq1 : sc (p.re * q.re + c * p.imI * q.imI + d * p.imJ * q.imJ - c * d * p.imK * q.imK) =
            sc (p.re * q.re) + sc (p.imI * q.imI * c) + sc (p.imJ * q.imJ * d) -
              sc (p.imK * q.imK * (c * d)) := by
          rw [show p.re * q.re + c * p.imI * q.imI + d * p.imJ * q.imJ - c * d * p.imK * q.imK =
            p.re * q.re + p.imI * q.imI * c + p.imJ * q.imJ * d + -(p.imK * q.imK * (c * d)) by ring]
          simp only [hsc_add, hsc_neg, sub_eq_add_neg]
        have heq2 : sc (p.re * q.imI + p.imI * q.re - d * p.imJ * q.imK + d * p.imK * q.imJ) =
            sc (p.re * q.imI) + sc (p.imI * q.re) - sc (p.imJ * q.imK * d) +
              sc (p.imK * q.imJ * d) := by
          rw [show p.re * q.imI + p.imI * q.re - d * p.imJ * q.imK + d * p.imK * q.imJ =
            p.re * q.imI + p.imI * q.re + -(p.imJ * q.imK * d) + p.imK * q.imJ * d by ring]
          simp only [hsc_add, hsc_neg, sub_eq_add_neg]
        have heq3 : sc (p.re * q.imJ + c * p.imI * q.imK + p.imJ * q.re - c * p.imK * q.imI) =
            sc (p.re * q.imJ) + sc (p.imI * q.imK * c) + sc (p.imJ * q.re) -
              sc (p.imK * q.imI * c) := by
          rw [show p.re * q.imJ + c * p.imI * q.imK + p.imJ * q.re - c * p.imK * q.imI =
            p.re * q.imJ + p.imI * q.imK * c + p.imJ * q.re + -(p.imK * q.imI * c) by ring]
          simp only [hsc_add, hsc_neg, sub_eq_add_neg]
        have heq4 : sc (p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re) =
            sc (p.re * q.imK) + sc (p.imI * q.imJ) - sc (p.imJ * q.imI) + sc (p.imK * q.re) := by
          rw [sub_eq_add_neg, sub_eq_add_neg]; simp only [hsc_add, hsc_neg]
        rw [heq1, heq2, heq3, heq4]
        simp only [add_mul, sub_mul]
        abel
      exact hRHS.symm }

/-- `ZMod m`-linearity of any `RingHom` between quaternion algebras over `ZMod m` (`m ≠ 0`). -/
private lemma quat_ringHom_scalar {m : ℕ} [NeZero m] {a b c d : ZMod m}
    (φ : QuaternionAlgebra (ZMod m) c 0 d →+* QuaternionAlgebra (ZMod m) a 0 b)
    (r : ZMod m) :
    φ ⟨r, 0, 0, 0⟩ = ⟨r, 0, 0, 0⟩ := by
  have hcast : ∀ n : ℕ, (n : QuaternionAlgebra (ZMod m) c 0 d) = ⟨(n : ZMod m), 0, 0, 0⟩ := by
    intro n; induction n with
    | zero => ext <;> simp
    | succ t ih => push_cast; rw [ih]; ext <;> simp
  have hcast' : ∀ n : ℕ, (n : QuaternionAlgebra (ZMod m) a 0 b) = ⟨(n : ZMod m), 0, 0, 0⟩ := by
    intro n; induction n with
    | zero => ext <;> simp
    | succ t ih => push_cast; rw [ih]; ext <;> simp
  rw [← ZMod.natCast_zmod_val r, ← hcast r.val, map_natCast, hcast' r.val]

/-- Coordinates of a quaternion as `Fin 4 → R`. -/
def quatToVec {R : Type*} [CommRing R] {a b : R} (q : QuaternionAlgebra R a 0 b) : Fin 4 → R :=
  ![q.re, q.imI, q.imJ, q.imK]

def vecToQuat {R : Type*} [CommRing R] {a b : R} (v : Fin 4 → R) : QuaternionAlgebra R a 0 b :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- Matrix representation of a `ZMod m`-algebra ring hom `H(c, d) →+* H(a, b)`. -/
def quatHomMatrix {m : ℕ} {a b c d : ZMod m}
    (φ : QuaternionAlgebra (ZMod m) c 0 d →+* QuaternionAlgebra (ZMod m) a 0 b) :
    Matrix (Fin 4) (Fin 4) (ZMod m) :=
  Matrix.of fun i j =>
    quatToVec (φ (vecToQuat (Pi.single j 1))) i

lemma quatHom_eq_mulVec {m : ℕ} [NeZero m] {a b c d : ZMod m}
    (φ : QuaternionAlgebra (ZMod m) c 0 d →+* QuaternionAlgebra (ZMod m) a 0 b)
    (q : QuaternionAlgebra (ZMod m) c 0 d) :
    quatToVec (φ q) = (quatHomMatrix φ).mulVec (quatToVec q) := by
  have hdecomp : q = ⟨q.re, 0, 0, 0⟩ * (vecToQuat (Pi.single 0 1)) +
      ⟨q.imI, 0, 0, 0⟩ * (vecToQuat (Pi.single 1 1)) +
      ⟨q.imJ, 0, 0, 0⟩ * (vecToQuat (Pi.single 2 1)) +
      ⟨q.imK, 0, 0, 0⟩ * (vecToQuat (Pi.single 3 1)) := by
    ext <;> simp [vecToQuat]
  have hmul_sc : ∀ (r : ZMod m) (p : QuaternionAlgebra (ZMod m) a 0 b),
      quatToVec (⟨r, 0, 0, 0⟩ * p) = fun i => r * quatToVec p i := by
    intro r p; ext i; fin_cases i <;> simp [quatToVec]
  have hadd_v : ∀ p1 p2 : QuaternionAlgebra (ZMod m) a 0 b,
      quatToVec (p1 + p2) = fun i => quatToVec p1 i + quatToVec p2 i := by
    intro p1 p2; ext i; fin_cases i <;> simp [quatToVec]
  conv_lhs => rw [hdecomp]
  simp only [map_add, map_mul, quat_ringHom_scalar, hadd_v, hmul_sc]
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, quatHomMatrix, quatToVec]
  ring

lemma quatHomMatrix_comp {m : ℕ} [NeZero m] {a b c d e f : ZMod m}
    (φ : QuaternionAlgebra (ZMod m) c 0 d →+* QuaternionAlgebra (ZMod m) a 0 b)
    (ψ : QuaternionAlgebra (ZMod m) e 0 f →+* QuaternionAlgebra (ZMod m) c 0 d) :
    quatHomMatrix (φ.comp ψ) = quatHomMatrix φ * quatHomMatrix ψ := by
  ext i j
  have h := congrFun (quatHom_eq_mulVec φ (ψ (vecToQuat (Pi.single j 1)))) i
  simpa [quatHomMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

lemma quatHomMatrix_id {m : ℕ} (a b : ZMod m) :
    quatHomMatrix (RingHom.id (QuaternionAlgebra (ZMod m) a 0 b)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatHomMatrix, quatToVec, vecToQuat, Pi.single_apply]

lemma isUnit_det_of_ringEquiv {m : ℕ} [NeZero m] {a b c d : ZMod m}
    (e : QuaternionAlgebra (ZMod m) c 0 d ≃+* QuaternionAlgebra (ZMod m) a 0 b) :
    IsUnit (quatHomMatrix e.toRingHom).det := by
  have h1 : quatHomMatrix e.toRingHom * quatHomMatrix e.symm.toRingHom = 1 := by
    rw [← quatHomMatrix_comp]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by
      apply RingHom.ext; intro q; exact e.apply_symm_apply q
    rw [hcomp, quatHomMatrix_id]
  have hdet : (quatHomMatrix e.toRingHom).det * (quatHomMatrix e.symm.toRingHom).det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact ⟨⟨_, _, hdet, by rw [mul_comm]; exact hdet⟩, rfl⟩

lemma ringEquiv_of_isUnit_det {m : ℕ} [NeZero m] {a b c d : ZMod m}
    (φ : QuaternionAlgebra (ZMod m) c 0 d →+* QuaternionAlgebra (ZMod m) a 0 b)
    (hdet : IsUnit (quatHomMatrix φ).det) :
    Nonempty (QuaternionAlgebra (ZMod m) c 0 d ≃+* QuaternionAlgebra (ZMod m) a 0 b) := by
  let M := quatHomMatrix φ
  obtain ⟨Minv, hMM, hMinvM, _⟩ := matrix_inv_of_isUnit_det M hdet
  have hbi : Function.Bijective φ := by
    refine ⟨fun p q hpq => ?_, fun r => ?_⟩
    · have h1 := congrArg quatToVec hpq
      rw [quatHom_eq_mulVec, quatHom_eq_mulVec] at h1
      have h2 := congrArg Minv.mulVec h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec,
        Matrix.one_mulVec] at h2
      ext
      · exact congrFun h2 0
      · exact congrFun h2 1
      · exact congrFun h2 2
      · exact congrFun h2 3
    · refine ⟨vecToQuat (Minv.mulVec (quatToVec r)), ?_⟩
      have h1 : quatToVec (φ (vecToQuat (Minv.mulVec (quatToVec r)))) = quatToVec r := by
        rw [quatHom_eq_mulVec]
        have hvt : quatToVec (vecToQuat (a := c) (b := d) (Minv.mulVec (quatToVec r))) =
            Minv.mulVec (quatToVec r) := by
          ext i; fin_cases i <;> rfl
        rw [hvt, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
      ext
      · exact congrFun h1 0
      · exact congrFun h1 1
      · exact congrFun h1 2
      · exact congrFun h1 3
  exact ⟨RingEquiv.ofBijective φ hbi⟩

/-- **Lemma 3 (`lem:red`)** for any prime power `p ^ k` (`p = 2 → 2 ≤ k`). -/
theorem lem_red_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) (h2k : p = 2 → 2 ≤ k)
    (a b c d : ZMod (p ^ k)) :
    Nonempty (QuaternionAlgebra (ZMod (p ^ k)) c 0 d ≃+*
      QuaternionAlgebra (ZMod (p ^ k)) a 0 b) ↔
    ∃ x y : Fin 3 → ZMod (p ^ k),
      QForm a b x = c ∧ QForm a b y = d ∧ 2 * BForm a b x y = 0 ∧
      IsUnit (QStar a b (cross3 x y)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let R := ZMod (p ^ k)
  let f := modPHom p k hk
  constructor
  · rintro ⟨e⟩
    let X : QuaternionAlgebra R a 0 b := e ⟨0, 1, 0, 0⟩
    let Y : QuaternionAlgebra R a 0 b := e ⟨0, 0, 1, 0⟩
    let x0 : R := X.re
    let y0 : R := Y.re
    let x : Fin 3 → R := ![X.imI, X.imJ, X.imK]
    let y : Fin 3 → R := ![Y.imI, Y.imJ, Y.imK]
    have hdet4 : IsUnit (quatHomMatrix e.toRingHom).det := isUnit_det_of_ringEquiv e
    -- Column 0 of `quatHomMatrix e` is `[1, 0, 0, 0]`, so det4 = det3 of imaginary parts of X, Y, X*Y
    let M3 : Matrix (Fin 3) (Fin 3) R :=
      Matrix.of fun i j =>
        ![![X.imI, X.imJ, X.imK], ![Y.imI, Y.imJ, Y.imK],
          ![(X * Y).imI, (X * Y).imJ, (X * Y).imK]] j i
    have hM_cols : quatHomMatrix e.toRingHom =
        Matrix.of ![![1, X.re, Y.re, (X * Y).re],
                    ![0, X.imI, Y.imI, (X * Y).imI],
                    ![0, X.imJ, Y.imJ, (X * Y).imJ],
                    ![0, X.imK, Y.imK, (X * Y).imK]] := by
      have h0 : vecToQuat (a := c) (b := d) (Pi.single 0 1) = 1 := by
        ext <;> simp [vecToQuat]
      have h1 : vecToQuat (a := c) (b := d) (Pi.single 1 1) = ⟨0, 1, 0, 0⟩ := by
        ext <;> simp [vecToQuat]
      have h2 : vecToQuat (a := c) (b := d) (Pi.single 2 1) = ⟨0, 0, 1, 0⟩ := by
        ext <;> simp [vecToQuat]
      have h3 : vecToQuat (a := c) (b := d) (Pi.single 3 1) =
          (⟨0, 1, 0, 0⟩ : QuaternionAlgebra R c 0 d) * ⟨0, 0, 1, 0⟩ := by
        ext <;> simp [vecToQuat]
      ext i j
      fin_cases j
      · fin_cases i <;> simp [quatHomMatrix, h0, quatToVec]
      · fin_cases i <;> simp [quatHomMatrix, h1, quatToVec, X]
      · fin_cases i <;> simp [quatHomMatrix, h2, quatToVec, Y]
      · have he3 : e (vecToQuat (Pi.single 3 1)) = X * Y := by rw [h3, map_mul]
        fin_cases i <;> simp [quatHomMatrix, he3, quatToVec]
    have hdet_eq : (quatHomMatrix e.toRingHom).det = M3.det := by
      rw [hM_cols, Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecTail_cons, vecHead_cons, mul_zero,
        zero_mul, add_zero, pow_zero, one_mul, Fin.val_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hdet3 : IsUnit M3.det := hdet_eq ▸ hdet4
    -- Since det M3 is a unit, column 0 (`x`) and column 1 (`y`) each have a unit coordinate
    have hx_unit : ∃ i : Fin 3, IsUnit (x i) := by
      by_contra hall
      push Not at hall
      have hmod0 : ∀ i : Fin 3, f (x i) = 0 := fun i => by
        by_contra hne; exact hall i ((isUnit_zmod_prime_pow_iff hp hk _).mpr hne)
      have hdet0 : f M3.det = 0 := by
        rw [Matrix.det_fin_three]
        simp only [M3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, vecTail_cons, vecHead_cons]
        have h0 := hmod0 0; have h1 := hmod0 1; have h2 := hmod0 2
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons] at h0 h1 h2
        simp [map_add, map_sub, map_mul, h0, h1, h2]
      exact ((isUnit_zmod_prime_pow_iff hp hk _).mp hdet3) hdet0
    have hy_unit : ∃ i : Fin 3, IsUnit (y i) := by
      by_contra hall
      push Not at hall
      have hmod0 : ∀ i : Fin 3, f (y i) = 0 := fun i => by
        by_contra hne; exact hall i ((isUnit_zmod_prime_pow_iff hp hk _).mpr hne)
      have hdet0 : f M3.det = 0 := by
        rw [Matrix.det_fin_three]
        simp only [M3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, vecTail_cons, vecHead_cons]
        have h0 := hmod0 0; have h1 := hmod0 1; have h2 := hmod0 2
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons] at h0 h1 h2
        simp [map_add, map_sub, map_mul, h0, h1, h2]
      exact ((isUnit_zmod_prime_pow_iff hp hk _).mp hdet3) hdet0
    -- X^2 = ⟨c, 0, 0, 0⟩ and Y^2 = ⟨d, 0, 0, 0⟩ and X*Y + Y*X = 0
    have hX2 : X * X = ⟨c, 0, 0, 0⟩ := by
      have h : (⟨0, 1, 0, 0⟩ : QuaternionAlgebra R c 0 d) * ⟨0, 1, 0, 0⟩ = ⟨c, 0, 0, 0⟩ := by
        ext <;> simp
      calc X * X = e (⟨0, 1, 0, 0⟩ * ⟨0, 1, 0, 0⟩) := (map_mul e _ _).symm
        _ = e ⟨c, 0, 0, 0⟩ := by rw [h]
        _ = ⟨c, 0, 0, 0⟩ := quat_ringHom_scalar e.toRingHom c
    have hY2 : Y * Y = ⟨d, 0, 0, 0⟩ := by
      have h : (⟨0, 0, 1, 0⟩ : QuaternionAlgebra R c 0 d) * ⟨0, 0, 1, 0⟩ = ⟨d, 0, 0, 0⟩ := by
        ext <;> simp
      calc Y * Y = e (⟨0, 0, 1, 0⟩ * ⟨0, 0, 1, 0⟩) := (map_mul e _ _).symm
        _ = e ⟨d, 0, 0, 0⟩ := by rw [h]
        _ = ⟨d, 0, 0, 0⟩ := quat_ringHom_scalar e.toRingHom d
    have hXY0 : X * Y + Y * X = 0 := by
      have h : (⟨0, 1, 0, 0⟩ : QuaternionAlgebra R c 0 d) * ⟨0, 0, 1, 0⟩ +
          ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ = 0 := by ext <;> simp
      calc X * Y + Y * X = e (⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ + ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩) := by
            rw [map_add, map_mul, map_mul]
        _ = e 0 := by rw [h]
        _ = 0 := map_zero e
    have h2x0 : 2 * x0 = 0 := by
      obtain ⟨i, hi⟩ := hx_unit
      have him : 2 * x0 * x i = 0 := by
        fin_cases i
        · have := congrArg QuaternionAlgebra.imI hX2
          simp only [QuaternionAlgebra.imI_mul] at this
          change 2 * X.re * X.imI = 0; linear_combination this
        · have := congrArg QuaternionAlgebra.imJ hX2
          simp only [QuaternionAlgebra.imJ_mul] at this
          change 2 * X.re * X.imJ = 0; linear_combination this
        · have := congrArg QuaternionAlgebra.imK hX2
          simp only [QuaternionAlgebra.imK_mul] at this
          change 2 * X.re * X.imK = 0; linear_combination this
      exact hi.mul_left_eq_zero.mp him
    have h2y0 : 2 * y0 = 0 := by
      obtain ⟨i, hi⟩ := hy_unit
      have him : 2 * y0 * y i = 0 := by
        fin_cases i
        · have := congrArg QuaternionAlgebra.imI hY2
          simp only [QuaternionAlgebra.imI_mul] at this
          change 2 * Y.re * Y.imI = 0; linear_combination this
        · have := congrArg QuaternionAlgebra.imJ hY2
          simp only [QuaternionAlgebra.imJ_mul] at this
          change 2 * Y.re * Y.imJ = 0; linear_combination this
        · have := congrArg QuaternionAlgebra.imK hY2
          simp only [QuaternionAlgebra.imK_mul] at this
          change 2 * Y.re * Y.imK = 0; linear_combination this
      exact hi.mul_left_eq_zero.mp him
    obtain ⟨hx0_sq, hx0_mod⟩ := two_mul_eq_zero_imp hp hk h2k h2x0
    obtain ⟨hy0_sq, hy0_mod⟩ := two_mul_eq_zero_imp hp hk h2k h2y0
    refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · have hre := congrArg QuaternionAlgebra.re hX2
      simp only [QuaternionAlgebra.re_mul] at hre
      simp only [QForm, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons]
      linear_combination hre - hx0_sq
    · have hre := congrArg QuaternionAlgebra.re hY2
      simp only [QuaternionAlgebra.re_mul] at hre
      simp only [QForm, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons]
      linear_combination hre - hy0_sq
    · have hre := congrArg QuaternionAlgebra.re hXY0
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_zero] at hre
      simp only [BForm, x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons]
      linear_combination hre - y0 * h2x0
    · rw [isUnit_zmod_prime_pow_iff hp hk]
      have hdet_mod : f M3.det = f (QStar a b (cross3 x y)) := by
        rw [← det_cols_diagD_cross3 a b x y]
        rw [Matrix.det_fin_three, Matrix.det_fin_three]
        simp only [M3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, vecTail_cons, vecHead_cons, x, y, diagD, cross3,
          QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
        simp only [map_add, map_sub, map_mul, map_neg, map_zero]
        have hx0' : f X.re = 0 := hx0_mod
        have hy0' : f Y.re = 0 := hy0_mod
        rw [hx0', hy0']
        ring
      rw [← hdet_mod]
      exact (isUnit_zmod_prime_pow_iff hp hk _).mp hdet3
  · rintro ⟨x, y, hx, hy, hxy, hQstar⟩
    let φ := quatHomOfPure x y hx hy hxy
    apply ringEquiv_of_isUnit_det φ
    have hM_cols : quatHomMatrix φ =
        Matrix.of ![![1, 0, 0, BForm a b x y],
                    ![0, x 0, y 0, (diagD a b (cross3 x y)) 0],
                    ![0, x 1, y 1, (diagD a b (cross3 x y)) 1],
                    ![0, x 2, y 2, (diagD a b (cross3 x y)) 2]] := by
      have hφ0 : φ (vecToQuat (Pi.single 0 1)) = 1 := by
        ext <;> simp [φ, quatHomOfPure, vecToQuat]
      have hφ1 : φ (vecToQuat (Pi.single 1 1)) = pureQuat a b x := by
        ext <;> simp [φ, quatHomOfPure, vecToQuat, pureQuat]
      have hφ2 : φ (vecToQuat (Pi.single 2 1)) = pureQuat a b y := by
        ext <;> simp [φ, quatHomOfPure, vecToQuat, pureQuat]
      have hφ3 : φ (vecToQuat (Pi.single 3 1)) = pureQuat a b x * pureQuat a b y := by
        ext <;> simp [φ, quatHomOfPure, vecToQuat]
      ext i j
      fin_cases j
      · fin_cases i <;> simp [quatHomMatrix, hφ0, quatToVec]
      · fin_cases i <;> simp [quatHomMatrix, hφ1, quatToVec, pureQuat]
      · fin_cases i <;> simp [quatHomMatrix, hφ2, quatToVec, pureQuat]
      · fin_cases i <;> simp [quatHomMatrix, hφ3, pureQuat_mul, quatToVec]
    have hdet_eq : (quatHomMatrix φ).det = QStar a b (cross3 x y) := by
      rw [← det_cols_diagD_cross3 a b x y, hM_cols, Matrix.det_succ_column_zero]
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, vecTail_cons, vecHead_cons, mul_zero,
        zero_mul, add_zero, pow_zero, one_mul, Fin.val_zero]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [hdet_eq]
    exact hQstar

private lemma zmod2_sq (w : ZMod 2) : w ^ 2 = w := by fin_cases w <;> rfl
private lemma zmod2_neg (w : ZMod 2) : -w = w := by fin_cases w <;> rfl
private lemma zmod2_sub (u w : ZMod 2) : u - w = u + w := by fin_cases u <;> fin_cases w <;> rfl

/-- Helper for Step 3 of Theorem A: given an invertible 3×3 matrix `M` over `ZMod p`, there exist
`μ, lam : ZMod p` such that `QStar a b (cross3 (col0 + μ col2) (col1 + lam col2)) ≠ 0`. -/
private lemma exists_shift_QStar_ne_zero {p : ℕ} (hp : Nat.Prime p)
    (a b : ZMod p) (M : Matrix (Fin 3) (Fin 3) (ZMod p)) (hdet : M.det ≠ 0) :
    ∃ μ lam : ZMod p,
      let x := fun i => M i 0
      let y := fun i => M i 1
      let z := fun i => M i 2
      QStar a b (cross3 (x + μ • z) (y + lam • z)) ≠ 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let x : Fin 3 → ZMod p := fun i => M i 0
  let y : Fin 3 → ZMod p := fun i => M i 1
  let z : Fin 3 → ZMod p := fun i => M i 2
  let v0 : Fin 3 → ZMod p := cross3 x y
  let v1 : Fin 3 → ZMod p := cross3 z y
  let v2 : Fin 3 → ZMod p := cross3 x z
  -- Notice `v0, v1, v2` form a basis of `(ZMod p)^3` (their matrix is `adj(M)` up to row signs)
  let V : Matrix (Fin 3) (Fin 3) (ZMod p) := Matrix.of fun i j => ![v0, v1, v2] j i
  have hVdet : V.det = M.det ^ 2 := by
    rw [Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [V, v0, v1, v2, x, y, z, cross3, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
    ring
  have hVne : V.det ≠ 0 := by
    rw [hVdet]; exact pow_ne_zero 2 hdet
  -- Express `e_2 = (0, 0, 1)` as a linear combination `c0 v0 + c1 v1 + c2 v2`
  let c : Fin 3 → ZMod p := (V.det⁻¹ • V.adjugate).mulVec ![0, 0, 1]
  have hc : V.mulVec c = ![0, 0, 1] := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate]
    have h1 : V.det⁻¹ • (V.det • (1 : Matrix (Fin 3) (Fin 3) (ZMod p))) = 1 := by
      rw [smul_smul, inv_mul_cancel₀ hVne, one_smul]
    rw [h1, Matrix.one_mulVec]
  have hc_lin : c 0 • v0 + c 1 • v1 + c 2 • v2 = ![0, 0, 1] := by
    ext i
    have hi := congrFun hc i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, V, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hi
  have hcross_expand : ∀ μ lam : ZMod p,
      cross3 (x + μ • z) (y + lam • z) = v0 + μ • v1 + lam • v2 := by
    intro μ lam; ext i; fin_cases i <;>
      simp [cross3, v0, v1, v2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  by_contra hall
  push Not at hall
  have hzero : ∀ μ lam : ZMod p, QStar a b (v0 + μ • v1 + lam • v2) = 0 := fun μ lam => by
    rw [← hcross_expand]
    by_contra hne
    exact hall μ lam hne
  by_cases hp2 : p = 2
  · subst hp2
    have hlin : ∀ w : Fin 3 → ZMod 2, QStar a b w = b * w 0 + a * w 1 + w 2 := by
      intro w; simp only [QStar, zmod2_sq, zmod2_neg, zmod2_sub]
    have h00 : b * v0 0 + a * v0 1 + v0 2 = 0 := by
      have := hzero 0 0; simpa [hlin] using this
    have h10 : b * v1 0 + a * v1 1 + v1 2 = 0 := by
      have := hzero 1 0
      simp only [hlin, one_smul, zero_smul, add_zero, Pi.add_apply] at this
      linear_combination this - h00
    have h01 : b * v2 0 + a * v2 1 + v2 2 = 0 := by
      have := hzero 0 1
      simp only [hlin, one_smul, zero_smul, add_zero, Pi.add_apply] at this
      linear_combination this - h00
    have he2 : b * (![0, 0, 1] : Fin 3 → ZMod 2) 0 + a * (![0, 0, 1] : Fin 3 → ZMod 2) 1 +
        (![0, 0, 1] : Fin 3 → ZMod 2) 2 = 0 := by
      rw [← hc_lin]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination c 0 * h00 + c 1 * h10 + c 2 * h01
    simp at he2
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle := Nat.le_of_dvd (by decide) hdvd
      have hge := hp.two_le
      omega
    let BStar : (Fin 3 → ZMod p) → (Fin 3 → ZMod p) → ZMod p :=
      fun u w => -b * u 0 * w 0 - a * u 1 * w 1 + u 2 * w 2
    have hQ_exp : ∀ (r s t : ZMod p),
        QStar a b (r • v0 + s • v1 + t • v2) =
          r ^ 2 * QStar a b v0 + s ^ 2 * QStar a b v1 + t ^ 2 * QStar a b v2 +
          2 * r * s * BStar v0 v1 + 2 * r * t * BStar v0 v2 + 2 * s * t * BStar v1 v2 := by
      intro r s t
      simp only [QStar, BStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h00 := hzero 0 0
    have h10 := hzero 1 0
    have hm10 := hzero (-1) 0
    have h01 := hzero 0 1
    have h0m1 := hzero 0 (-1)
    have h11 := hzero 1 1
    simp only [one_smul, zero_smul, add_zero] at h00 h10 hm10 h01 h0m1 h11
    have hq0 : QStar a b v0 = 0 := h00
    have h10_eq : QStar a b v0 + QStar a b v1 + 2 * BStar v0 v1 = 0 := by
      have h := hQ_exp 1 1 0
      simp only [one_smul, zero_smul, add_zero, one_pow, one_mul,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at h
      linear_combination -h + h10
    have hm10_eq : QStar a b v0 + QStar a b v1 - 2 * BStar v0 v1 = 0 := by
      have h := hQ_exp 1 (-1) 0
      simp only [one_smul, zero_smul, add_zero, one_pow, one_mul,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at h
      linear_combination -h + hm10
    have h01_eq : QStar a b v0 + QStar a b v2 + 2 * BStar v0 v2 = 0 := by
      have h := hQ_exp 1 0 1
      simp only [one_smul, zero_smul, add_zero, one_pow, one_mul,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at h
      linear_combination -h + h01
    have h0m1_eq : QStar a b v0 + QStar a b v2 - 2 * BStar v0 v2 = 0 := by
      have h := hQ_exp 1 0 (-1)
      simp only [one_smul, zero_smul, add_zero, one_pow, one_mul,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero] at h
      linear_combination -h + h0m1
    have hq1 : QStar a b v1 = 0 := by
      have hsum : 2 * QStar a b v1 = 0 := by linear_combination h10_eq + hm10_eq - 2 * hq0
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hq2 : QStar a b v2 = 0 := by
      have hsum : 2 * QStar a b v2 = 0 := by linear_combination h01_eq + h0m1_eq - 2 * hq0
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hb01 : BStar v0 v1 = 0 := by
      have hsum : 2 * BStar v0 v1 = 0 := by linear_combination h10_eq - hq0 - hq1
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hb02 : BStar v0 v2 = 0 := by
      have hsum : 2 * BStar v0 v2 = 0 := by linear_combination h01_eq - hq0 - hq2
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hb12 : BStar v1 v2 = 0 := by
      have h := hQ_exp 1 1 1
      simp only [one_smul, one_pow, one_mul, mul_one] at h
      have hsum : 2 * BStar v1 v2 = 0 := by
        linear_combination -h + h11 - hq0 - hq1 - hq2 - 2 * hb01 - 2 * hb02
      exact (mul_eq_zero.mp hsum).resolve_left h2ne
    have hcontra : QStar a b ![0, 0, 1] = 0 := by
      rw [← hc_lin, hQ_exp, hq0, hq1, hq2, hb01, hb02, hb12]
      ring
    simp [QStar] at hcontra

/-- **Theorem 5 / Theorem A** uniformly for any prime power `p ^ k` (`p = 2 → 2 ≤ k`). -/
theorem isometry_criterion_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (h2k : p = 2 → 2 ≤ k) (a b c d : ZMod (p ^ k)) :
    Nonempty (QuaternionAlgebra (ZMod (p ^ k)) c 0 d ≃+*
      QuaternionAlgebra (ZMod (p ^ k)) a 0 b) ↔ Isometric a b c d := by
  let R := ZMod (p ^ k)
  rw [lem_red_prime_pow hp hk h2k]
  constructor
  · rintro ⟨x, y, hx, hy, hxy, hQstar⟩
    let β : R := BForm a b x y
    have h2β : 2 * β = 0 := hxy
    have hβ2 : β ^ 2 = 0 := (two_mul_eq_zero_imp hp hk h2k h2β).1
    let z : Fin 3 → R := diagD a b (cross3 x y)
    have hXY : pureQuat a b x * pureQuat a b y = ⟨β, z 0, z 1, z 2⟩ := pureQuat_mul a b x y
    have hZeq : pureQuat a b z = pureQuat a b x * pureQuat a b y - ⟨β, 0, 0, 0⟩ := by
      rw [hXY]; ext <;> simp [pureQuat]
    have hYX : pureQuat a b y * pureQuat a b x = -(pureQuat a b x * pureQuat a b y) := by
      have h := pureQuat_anticomm a b x y
      rw [hxy] at h
      have h0 : pureQuat a b x * pureQuat a b y + pureQuat a b y * pureQuat a b x = 0 := by
        rw [show (0 : QuaternionAlgebra R a 0 b) = ⟨0, 0, 0, 0⟩ by ext <;> rfl]
        exact h
      exact eq_neg_of_add_eq_zero_right h0
    have hX2 : pureQuat a b x * pureQuat a b x = ⟨c, 0, 0, 0⟩ := by rw [pureQuat_sq, hx]
    have hY2 : pureQuat a b y * pureQuat a b y = ⟨d, 0, 0, 0⟩ := by rw [pureQuat_sq, hy]
    have hsc : ∀ (r : R) (q : QuaternionAlgebra R a 0 b), ⟨r, 0, 0, 0⟩ * q = q * ⟨r, 0, 0, 0⟩ := by
      intro r q; ext <;> simp <;> ring
    have hQz : QForm a b z = -(c * d) := by
      have hzz : pureQuat a b z * pureQuat a b z = ⟨-(c * d), 0, 0, 0⟩ := by
        rw [hZeq]
        have h1 : (pureQuat a b x * pureQuat a b y) * (pureQuat a b x * pureQuat a b y) =
            ⟨-(c * d), 0, 0, 0⟩ := by
          calc (pureQuat a b x * pureQuat a b y) * (pureQuat a b x * pureQuat a b y)
              = pureQuat a b x * ((pureQuat a b y * pureQuat a b x) * pureQuat a b y) := by
                  simp only [mul_assoc]
            _ = -(pureQuat a b x * pureQuat a b x * (pureQuat a b y * pureQuat a b y)) := by
                  rw [hYX]; simp only [neg_mul, mul_neg, mul_assoc]
            _ = -(⟨c, 0, 0, 0⟩ * ⟨d, 0, 0, 0⟩) := by rw [hX2, hY2]
            _ = ⟨-(c * d), 0, 0, 0⟩ := by ext <;> simp
        have h2 : (⟨β, 0, 0, 0⟩ : QuaternionAlgebra R a 0 b) * ⟨β, 0, 0, 0⟩ = 0 := by
          ext <;> simp [show β * β = 0 by rw [← sq]; exact hβ2]
        have h3 : (⟨β, 0, 0, 0⟩ : QuaternionAlgebra R a 0 b) + ⟨β, 0, 0, 0⟩ = 0 := by
          ext <;> simp [show β + β = 0 by linear_combination h2β]
        calc (pureQuat a b x * pureQuat a b y - ⟨β, 0, 0, 0⟩) *
              (pureQuat a b x * pureQuat a b y - ⟨β, 0, 0, 0⟩)
            = (pureQuat a b x * pureQuat a b y) * (pureQuat a b x * pureQuat a b y) -
              (⟨β, 0, 0, 0⟩ + ⟨β, 0, 0, 0⟩) * (pureQuat a b x * pureQuat a b y) +
              ⟨β, 0, 0, 0⟩ * ⟨β, 0, 0, 0⟩ := by
                rw [sub_mul, mul_sub, mul_sub, ← hsc β (pureQuat a b x * pureQuat a b y), add_mul]
                abel
          _ = ⟨-(c * d), 0, 0, 0⟩ := by rw [h1, h2, h3, zero_mul, sub_zero, add_zero]
      rw [pureQuat_sq] at hzz
      exact congrArg QuaternionAlgebra.re hzz
    have h2Bxz : 2 * BForm a b x z = 0 := by
      have hxz : pureQuat a b x * pureQuat a b z + pureQuat a b z * pureQuat a b x = 0 := by
        rw [hZeq, mul_sub, sub_mul, ← mul_assoc, hX2, mul_assoc, hYX, mul_neg, ← mul_assoc, hX2]
        have h3 : (⟨β, 0, 0, 0⟩ : QuaternionAlgebra R a 0 b) + ⟨β, 0, 0, 0⟩ = 0 := by
          ext <;> simp [show β + β = 0 by linear_combination h2β]
        rw [← hsc β (pureQuat a b x)]
        calc ⟨c, 0, 0, 0⟩ * pureQuat a b y - ⟨β, 0, 0, 0⟩ * pureQuat a b x +
              (-(⟨c, 0, 0, 0⟩ * pureQuat a b y) - ⟨β, 0, 0, 0⟩ * pureQuat a b x)
            = -((⟨β, 0, 0, 0⟩ + ⟨β, 0, 0, 0⟩) * pureQuat a b x) := by rw [add_mul]; abel
          _ = 0 := by rw [h3, zero_mul, neg_zero]
      rw [pureQuat_anticomm] at hxz
      exact congrArg QuaternionAlgebra.re hxz
    have h2Byz : 2 * BForm a b y z = 0 := by
      have hyz : pureQuat a b y * pureQuat a b z + pureQuat a b z * pureQuat a b y = 0 := by
        rw [hZeq, mul_sub, sub_mul, ← mul_assoc, hYX, neg_mul, mul_assoc, hY2]
        have h3 : (⟨β, 0, 0, 0⟩ : QuaternionAlgebra R a 0 b) + ⟨β, 0, 0, 0⟩ = 0 := by
          ext <;> simp [show β + β = 0 by linear_combination h2β]
        rw [← hsc β (pureQuat a b y)]
        calc -(pureQuat a b x * ⟨d, 0, 0, 0⟩) - ⟨β, 0, 0, 0⟩ * pureQuat a b y +
              (pureQuat a b x * ⟨d, 0, 0, 0⟩ - ⟨β, 0, 0, 0⟩ * pureQuat a b y)
            = -((⟨β, 0, 0, 0⟩ + ⟨β, 0, 0, 0⟩) * pureQuat a b y) := by rw [add_mul]; abel
          _ = 0 := by rw [h3, zero_mul, neg_zero]
      rw [pureQuat_anticomm] at hyz
      exact congrArg QuaternionAlgebra.re hyz
    let M : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i j => ![x, y, z] j i
    refine ⟨M, ?_, fun ξ => ?_⟩
    · rw [det_cols_diagD_cross3]; exact hQstar
    · have hmv : M.mulVec ξ = ξ 0 • x + ξ 1 • y + ξ 2 • z := by
        ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hmv, QForm_add, QForm_add, QForm_smul, QForm_smul, QForm_smul,
        BForm_add_left, BForm_smul_left, BForm_smul_left, BForm_smul_left,
        BForm_smul_right, BForm_smul_right, BForm_smul_right, hx, hy, hQz]
      simp only [QForm]
      linear_combination (ξ 0 * ξ 1) * hxy + (ξ 0 * ξ 2) * h2Bxz + (ξ 1 * ξ 2) * h2Byz
  · intro hiso
    rcases hiso with ⟨M, hMdet, hQ⟩
    let x : Fin 3 → R := fun i => M i 0
    let y : Fin 3 → R := fun i => M i 1
    let z : Fin 3 → R := fun i => M i 2
    have hMe0 : M.mulVec ![1, 0, 0] = x := by
      ext i; simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hMe1 : M.mulVec ![0, 1, 0] = y := by
      ext i; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hMe2 : M.mulVec ![0, 0, 1] = z := by
      ext i; simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hx : QForm a b x = c := by
      have := hQ ![1, 0, 0]; rw [hMe0] at this; simpa [QForm] using this
    have hy : QForm a b y = d := by
      have := hQ ![0, 1, 0]; rw [hMe1] at this; simpa [QForm] using this
    have hz : QForm a b z = -(c * d) := by
      have := hQ ![0, 0, 1]; rw [hMe2] at this; simpa [QForm] using this
    have h2Bxy : 2 * BForm a b x y = 0 := by
      have h1 := hQ ![1, 1, 0]
      have hm : M.mulVec ![1, 1, 0] = x + y := by
        ext i; simp [x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, QForm_add, hx, hy] at h1
      simp only [QForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons] at h1
      linear_combination h1
    have h2Bxz : 2 * BForm a b x z = 0 := by
      have h1 := hQ ![1, 0, 1]
      have hm : M.mulVec ![1, 0, 1] = x + z := by
        ext i; simp [x, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, QForm_add, hx, hz] at h1
      simp only [QForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons] at h1
      linear_combination h1
    have h2Byz : 2 * BForm a b y z = 0 := by
      have h1 := hQ ![0, 1, 1]
      have hm : M.mulVec ![0, 1, 1] = y + z := by
        ext i; simp [y, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, QForm_add, hy, hz] at h1
      simp only [QForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons] at h1
      linear_combination h1
    have hBxy2 : BForm a b x y ^ 2 = 0 := (two_mul_eq_zero_imp hp hk h2k h2Bxy).1
    have heq1 : a * b * QStar a b (cross3 x y) = c * d := by
      have hL := lagrange_QStar a b x y
      rw [hx, hy, hBxy2, sub_zero] at hL
      exact hL.symm
    -- Symmetric equation from `Isometric.symm`
    have hsym : Isometric c d a b := Isometric.symm ⟨M, hMdet, hQ⟩
    rcases hsym with ⟨M', _, hQ'⟩
    let x' : Fin 3 → R := fun i => M' i 0
    let y' : Fin 3 → R := fun i => M' i 1
    have hx' : QForm c d x' = a := by
      have := hQ' ![1, 0, 0]
      have hm : M'.mulVec ![1, 0, 0] = x' := by
        ext i; simp [x', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm] at this; simpa [QForm] using this
    have hy' : QForm c d y' = b := by
      have := hQ' ![0, 1, 0]
      have hm : M'.mulVec ![0, 1, 0] = y' := by
        ext i; simp [y', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm] at this; simpa [QForm] using this
    have h2Bxy' : 2 * BForm c d x' y' = 0 := by
      have h1 := hQ' ![1, 1, 0]
      have hm : M'.mulVec ![1, 1, 0] = x' + y' := by
        ext i; simp [x', y', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm, QForm_add, hx', hy'] at h1
      simp only [QForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons] at h1
      linear_combination h1
    have heq2 : c * d * QStar c d (cross3 x' y') = a * b := by
      have hL := lagrange_QStar c d x' y'
      rw [hx', hy', (two_mul_eq_zero_imp hp hk h2k h2Bxy').1, sub_zero] at hL
      exact hL.symm
    by_cases hab : a * b = 0
    · have hcd : c * d = 0 := by rw [← heq1, hab, zero_mul]
      have hz0 : QForm a b z = 0 := by rw [hz, hcd, neg_zero]
      let f := modPHom p k hk
      let Mbar : Matrix (Fin 3) (Fin 3) (ZMod p) := M.map f
      have hMbar_det : Mbar.det ≠ 0 := by
        have h : Mbar.det = f M.det := (RingHom.map_det f M).symm
        rw [h]
        exact (isUnit_zmod_prime_pow_iff hp hk _).mp hMdet
      obtain ⟨μbar, lamBar, hne⟩ := exists_shift_QStar_ne_zero hp (f a) (f b) Mbar hMbar_det
      have : NeZero p := ⟨hp.ne_zero⟩
      let μ : R := (μbar.val : R)
      let lam : R := (lamBar.val : R)
      have hμ_mod : f μ = μbar := by
        simp only [μ, map_natCast, ZMod.natCast_zmod_val]
      have hlam_mod : f lam = lamBar := by
        simp only [lam, map_natCast, ZMod.natCast_zmod_val]
      let x1 := x + μ • z
      let y1 := y + lam • z
      refine ⟨x1, y1, ?_, ?_, ?_, ?_⟩
      · simp only [x1, QForm_add, QForm_smul, hx, hz0, mul_zero, add_zero, BForm_smul_right]
        linear_combination μ * h2Bxz
      · simp only [y1, QForm_add, QForm_smul, hy, hz0, mul_zero, add_zero, BForm_smul_right]
        linear_combination lam * h2Byz
      · simp only [x1, y1, BForm_add_left, BForm_add_right, BForm_smul_left, BForm_smul_right,
          BForm_self, hz0, mul_zero, add_zero]
        rw [BForm_symm a b z y]
        linear_combination h2Bxy + lam * h2Bxz + μ * h2Byz
      · rw [isUnit_zmod_prime_pow_iff hp hk]
        have hmap : f (QStar a b (cross3 x1 y1)) =
            QStar (f a) (f b) (cross3 ((fun i => Mbar i 0) + μbar • (fun i => Mbar i 2))
              ((fun i => Mbar i 1) + lamBar • (fun i => Mbar i 2))) := by
          simp only [QStar, cross3, x1, y1, x, y, z, Mbar, Matrix.map_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul, map_pow,
            map_neg, hμ_mod, hlam_mod]
        rw [hmap]
        exact hne
    · refine ⟨x, y, hx, hy, h2Bxy, ?_⟩
      rw [isUnit_zmod_prime_pow_iff hp hk]
      intro hQ0
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      have : Fact (Nat.Prime p) := ⟨hp⟩
      -- QStar is divisible by p, so (a*b) = (a*b) * QStar * QStar' is divisible by p * (a*b), contradiction!
      have hloop : a * b * (QStar a b (cross3 x y) * QStar c d (cross3 x' y')) = a * b := by
        rw [← mul_assoc, heq1, heq2]
      have hprod0 : modPHom p k hk (QStar a b (cross3 x y) * QStar c d (cross3 x' y')) = 0 := by
        rw [map_mul, hQ0, zero_mul]
      have hunit : IsUnit (1 - QStar a b (cross3 x y) * QStar c d (cross3 x' y')) := by
        rw [isUnit_zmod_prime_pow_iff hp hk, map_sub, map_one, hprod0, sub_zero]
        exact one_ne_zero
      have hkill : a * b * (1 - QStar a b (cross3 x y) * QStar c d (cross3 x' y')) = 0 := by
        rw [mul_sub, mul_one, hloop, sub_self]
      exact hab (hunit.mul_left_eq_zero.mp hkill)

/-- **Theorem 5 / Theorem A (`arXiv:2612.46262`)** specialized to `ZMod (2 ^ k)` (`k ≥ 2`). -/
theorem thm_isometry_criterion_proof
    (k : ℕ) (hk : 2 ≤ k) (a b c d : ZMod (2 ^ k)) :
    Nonempty (QuaternionAlgebra (ZMod (2 ^ k)) c 0 d ≃+*
      QuaternionAlgebra (ZMod (2 ^ k)) a 0 b) ↔ Isometric a b c d :=
  isometry_criterion_prime_pow Nat.prime_two (by omega) (fun _ => hk) a b c d

end QuaternionRingsZn

end
