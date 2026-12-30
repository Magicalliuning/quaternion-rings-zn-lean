module

public import QuaternionRingsZn.Basic
public import QuaternionRingsZn.OddPrime

@[expose] public section

namespace QuaternionRingsZn

lemma natCast_mod_eq_zmod (m n : ℕ) : ((n % m : ℕ) : ZMod m) = (n : ZMod m) := by
  conv_rhs => rw [← Nat.mod_add_div n m]
  push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]

lemma zmod8_odd_cases {n : ℕ} (hn : n % 2 = 1) :
    (n : ZMod 8) = 1 ∨ (n : ZMod 8) = 3 ∨ (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7 := by
  rw [← natCast_mod_eq_zmod 8 n]
  have : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases this with h | h | h | h <;> rw [h]
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

lemma zmod2_of_odd {n : ℕ} (hn : n % 2 = 1) : (n : ZMod 2) = 1 := by
  rw [← natCast_mod_eq_zmod 2 n, hn]; rfl

lemma zmod4_sq_of_odd {n : ℕ} (hn : n % 2 = 1) : (n : ZMod 4) ^ 2 = 1 := by
  rw [← natCast_mod_eq_zmod 4 n]
  have : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases this with h | h <;> (rw [h]; decide)

/-!
# Setup for powers of 2: Hensel squares, radical, family separation, moves, lifting, and invariants

Implements Sections 4–7 and Lemma 14 (Invariants) of `arXiv:2612.46262` over `ZMod (2 ^ k)`.
-/

/-! ### Hensel's lemma for 2-adic squares (`Lemma 7`) -/

lemma hensel_sqrt_two_pow :
    ∀ k : ℕ, 1 ≤ k → ∀ w : ZMod (2 ^ k), w.val % 8 = 1 →
      ∃ t : ZMod (2 ^ k), IsUnit t ∧ t ^ 2 = w := by
  intro k hk
  induction k with
  | zero => omega
  | succ k' ih =>
    intro w hw
    have : NeZero (2 ^ (k' + 1)) := ⟨by positivity⟩
    by_cases hk3 : k' + 1 ≤ 3
    · -- For `k' + 1 ∈ {1, 2, 3}`, `2^(k'+1) ∣ 8`, so `w.val % 8 = 1` forces `w = 1`!
      refine ⟨1, isUnit_one, ?_⟩
      rw [one_pow]
      have hdvd : 2 ^ (k' + 1) ∣ 8 := by
        have h3 : k' + 1 = 1 ∨ k' + 1 = 2 ∨ k' + 1 = 3 := by omega
        rcases h3 with h | h | h <;> rw [h] <;> decide
      have hlt : w.val < 2 ^ (k' + 1) := ZMod.val_lt w
      have hlt8 : w.val < 8 := lt_of_lt_of_le hlt (Nat.le_of_dvd (by decide) hdvd)
      have hval1 : w.val = 1 := by omega
      apply ZMod.val_injective (2 ^ (k' + 1))
      have h1lt : 1 < 2 ^ (k' + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ k' + 1)
        omega
      have h1val : (1 : ZMod (2 ^ (k' + 1))).val = 1 := by
        have hc : (1 : ZMod (2 ^ (k' + 1))) = ((1 : ℕ) : ZMod (2 ^ (k' + 1))) := Nat.cast_one.symm
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
      rw [hval1, h1val]
    · have hk'3 : 3 ≤ k' := by omega
      have : NeZero (2 ^ k') := ⟨by positivity⟩
      let proj : ZMod (2 ^ (k' + 1)) →+* ZMod (2 ^ k') :=
        ZMod.castHom (Nat.pow_dvd_pow 2 (Nat.le_succ k')) (ZMod (2 ^ k'))
      have hproj_val : (proj w).val % 8 = 1 := by
        have h1 : (proj w).val = w.val % 2 ^ k' := by
          conv_lhs => rw [← ZMod.natCast_zmod_val w, map_natCast, ZMod.val_natCast]
        have h8dvd : 8 ∣ 2 ^ k' := by
          have : 2 ^ 3 ∣ 2 ^ k' := Nat.pow_dvd_pow 2 hk'3
          simpa using this
        rw [h1, Nat.mod_mod_of_dvd w.val h8dvd, hw]
      obtain ⟨t', ht'u, ht'sq⟩ := ih (by omega) (proj w) hproj_val
      let t : ZMod (2 ^ (k' + 1)) := (t'.val : ZMod (2 ^ (k' + 1)))
      have ht_proj : proj t = t' := by simp [t, proj]
      have hdiff0 : proj (w - t ^ 2) = 0 := by
        rw [map_sub, map_pow, ht_proj, ht'sq, sub_self]
      have hdvd : 2 ^ k' ∣ (w - t ^ 2).val := by
        have h1 : (((w - t ^ 2).val : ℕ) : ZMod (2 ^ k')) = 0 := by
          rw [← map_natCast proj, ZMod.natCast_zmod_val, hdiff0]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      rcases hdvd with ⟨q, hq⟩
      have hdiff_eq : w - t ^ 2 = (2 : ZMod (2 ^ (k' + 1))) ^ k' * (q : ZMod (2 ^ (k' + 1))) := by
        have h1 : ((2 ^ k' * q : ℕ) : ZMod (2 ^ (k' + 1))) = w - t ^ 2 := by
          rw [← hq, ZMod.natCast_zmod_val]
        simpa using h1.symm
      -- `t` is odd, so `t = 1 + 2 * m` for some `m`
      have ht_odd : ∃ m : ZMod (2 ^ (k' + 1)), t = 1 + 2 * m := by
        have ht'_odd : t'.val % 2 = 1 := by
          have hu := (isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) t').mp ht'u
          unfold modPHom at hu
          rw [← ZMod.natCast_zmod_val t', map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hu
          omega
        refine ⟨((t'.val / 2 : ℕ) : ZMod (2 ^ (k' + 1))), ?_⟩
        have hnat : t'.val = 1 + 2 * (t'.val / 2) := by omega
        dsimp only [t]
        conv_lhs => rw [hnat]
        push_cast; rfl
      obtain ⟨m, hm⟩ := ht_odd
      let t1 : ZMod (2 ^ (k' + 1)) :=
        t + (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) * (q : ZMod (2 ^ (k' + 1)))
      have hpow0 : (2 : ZMod (2 ^ (k' + 1))) ^ (k' + 1) = 0 := by
        change ((2 : ℕ) : ZMod (2 ^ (k' + 1))) ^ (k' + 1) = 0
        rw [← Nat.cast_pow]; exact ZMod.natCast_self _
      have hpow_sq : (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) * (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) = 0 := by
        rw [← pow_add]
        have hcast : ((2 ^ ((k' - 1) + (k' - 1)) : ℕ) : ZMod (2 ^ (k' + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
        simpa using hcast
      have h2k : 2 * (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) = (2 : ZMod (2 ^ (k' + 1))) ^ k' := by
        rw [← pow_succ']; congr 1; omega
      have h2k1 : 2 * (2 : ZMod (2 ^ (k' + 1))) ^ k' = 0 := by
        rw [← pow_succ']; exact hpow0
      refine ⟨t1, ?_, ?_⟩
      · rw [isUnit_zmod_prime_pow_iff Nat.prime_two (by omega)]
        dsimp only [t1]
        rw [hm, map_add, map_add, map_one, map_mul, map_mul, map_pow]
        have h2mod : modPHom 2 (k' + 1) (by omega) 2 = 0 := by
          unfold modPHom; rw [map_ofNat]; decide
        rw [h2mod, zero_mul, zero_pow (by omega), zero_mul, add_zero, add_zero]
        exact one_ne_zero
      · dsimp only [t1]
        have hexp : (t + (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) * (q : ZMod (2 ^ (k' + 1)))) ^ 2 =
            t ^ 2 + (2 * (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1)) * t * (q : ZMod (2 ^ (k' + 1))) +
            ((2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1) * (2 : ZMod (2 ^ (k' + 1))) ^ (k' - 1)) *
              (q : ZMod (2 ^ (k' + 1))) ^ 2 := by ring
        rw [hexp, h2k, hpow_sq, zero_mul, add_zero]
        have hcross : (2 : ZMod (2 ^ (k' + 1))) ^ k' * t * (q : ZMod (2 ^ (k' + 1))) =
            (2 : ZMod (2 ^ (k' + 1))) ^ k' * (q : ZMod (2 ^ (k' + 1))) := by
          rw [hm]; linear_combination (m * (q : ZMod (2 ^ (k' + 1)))) * h2k1
        rw [hcross, ← hdiff_eq]; ring

/-- Two odd elements of `ZMod (2 ^ k)` congruent mod 8 differ by a square of a unit. -/
lemma unit_eq_mul_sq_of_mod_eight {k : ℕ} (hk : 1 ≤ k) {u u' : ZMod (2 ^ k)}
    (hu : IsUnit u) (hmod : u.val % 8 = u'.val % 8) :
    ∃ t : ZMod (2 ^ k), IsUnit t ∧ u' = u * t ^ 2 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hu_odd : u.val % 2 = 1 := by
    have h1 := (isUnit_zmod_prime_pow_iff Nat.prime_two hk u).mp hu
    unfold modPHom at h1
    rw [← ZMod.natCast_zmod_val u, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h1
    omega
  rcases hu with ⟨uu, huu⟩
  let w : ZMod (2 ^ k) := u' * (uu⁻¹ : (ZMod (2 ^ k))ˣ)
  have hw_mod : w.val % 8 = 1 := by
    -- Notice `u * w = u'`, so `(u.val * w.val) % 8 = u'.val % 8 = u.val % 8` when `k ≥ 3`!
    by_cases hk3 : k ≤ 3
    · have hdvd : 2 ^ k ∣ 8 := by
        have h3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases h3 with rfl | rfl | rfl <;> decide
      have hlt1 : u.val < 8 := lt_of_lt_of_le (ZMod.val_lt u) (Nat.le_of_dvd (by decide) hdvd)
      have hlt2 : u'.val < 8 := lt_of_lt_of_le (ZMod.val_lt u') (Nat.le_of_dvd (by decide) hdvd)
      have hueq : u = u' := ZMod.val_injective (2 ^ k) (by omega)
      have hw1 : w = 1 := by
        dsimp only [w]; rw [← hueq, ← huu, Units.mul_inv]
      have h1lt : 1 < 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
        omega
      have h1val : (1 : ZMod (2 ^ k)).val = 1 := by
        have hc : (1 : ZMod (2 ^ k)) = ((1 : ℕ) : ZMod (2 ^ k)) := Nat.cast_one.symm
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h1lt]
      rw [hw1, h1val]
    · have h8dvd : 8 ∣ 2 ^ k := by
        have : 2 ^ 3 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        simpa using this
      have hmul : u * w = u' := by
        dsimp only [w]; rw [mul_comm u', ← mul_assoc, ← huu, Units.mul_inv, one_mul]
      have hval_mul : (u.val * w.val) % 8 = u'.val % 8 := by
        have h1 : (u * w).val = (u.val * w.val) % 2 ^ k := ZMod.val_mul u w
        rw [← hmul, h1, Nat.mod_mod_of_dvd _ h8dvd]
      rw [← hmod] at hval_mul
      -- Since `u.val % 8 ∈ {1, 3, 5, 7}`, `(u.val * w.val) % 8 = u.val % 8` forces `w.val % 8 = 1`!
      have hu8 : u.val % 8 = 1 ∨ u.val % 8 = 3 ∨ u.val % 8 = 5 ∨ u.val % 8 = 7 := by omega
      have hprod : ((u.val % 8) * (w.val % 8)) % 8 = u.val % 8 := by
        rw [← Nat.mul_mod, hval_mul]
      rcases hu8 with h | h | h | h <;> (rw [h] at hprod; omega)
  obtain ⟨t, ht, htsq⟩ := hensel_sqrt_two_pow k hk w hw_mod
  refine ⟨t, ht, ?_⟩
  rw [htsq]
  dsimp only [w]; rw [mul_comm u', ← mul_assoc, ← huu, Units.mul_inv, one_mul]

/-- If `a = 2^s * u`, `u` only matters modulo `2^(min 3 (k - s))` up to isometry! -/
lemma isometric_of_mod_prec {k : ℕ} (hk : 1 ≤ k) {s r : ℕ} (hs : s ≤ k) (hr : r ≤ k)
    {u u' v v' : ZMod (2 ^ k)} (hu : IsUnit u) (hv : IsUnit v)
    (hu_mod : u.val % 2 ^ min 3 (k - s) = u'.val % 2 ^ min 3 (k - s))
    (hv_mod : v.val % 2 ^ min 3 (k - r) = v'.val % 2 ^ min 3 (k - r)) :
    Isometric ((2 : ZMod (2 ^ k)) ^ s * u) ((2 : ZMod (2 ^ k)) ^ r * v)
      ((2 : ZMod (2 ^ k)) ^ s * u') ((2 : ZMod (2 ^ k)) ^ r * v') := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have h1 : ∀ {m : ℕ} (hm : m ≤ k) {x y : ZMod (2 ^ k)}, IsUnit x →
      x.val % 2 ^ min 3 (k - m) = y.val % 2 ^ min 3 (k - m) →
      ∃ t : ZMod (2 ^ k), IsUnit t ∧
        (2 : ZMod (2 ^ k)) ^ m * y = ((2 : ZMod (2 ^ k)) ^ m * x) * t ^ 2 := by
    intro m hm x y hx hxy
    by_cases h3 : 3 ≤ k - m
    · rw [min_eq_left h3] at hxy
      obtain ⟨t, ht, hty⟩ := unit_eq_mul_sq_of_mod_eight hk hx (by simpa using hxy)
      exact ⟨t, ht, by rw [hty]; ring⟩
    · rw [min_eq_right (by omega)] at hxy
      refine ⟨1, isUnit_one, ?_⟩
      rw [one_pow, mul_one]
      have hdvd : (2 : ℤ) ^ (k - m) ∣ (x.val : ℤ) - (y.val : ℤ) := by
        refine ⟨(x.val / 2 ^ (k - m) : ℤ) - (y.val / 2 ^ (k - m) : ℤ), ?_⟩
        have hx1 : (x.val : ℤ) = (2 : ℤ) ^ (k - m) * (x.val / 2 ^ (k - m) : ℤ) +
            (x.val % 2 ^ (k - m) : ℤ) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod x.val (2 ^ (k - m))).symm
          push_cast at this; exact this
        have hy1 : (y.val : ℤ) = (2 : ℤ) ^ (k - m) * (y.val / 2 ^ (k - m) : ℤ) +
            (y.val % 2 ^ (k - m) : ℤ) := by
          have := congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod y.val (2 ^ (k - m))).symm
          push_cast at this; exact this
        have hmodz : (x.val % 2 ^ (k - m) : ℤ) = (y.val % 2 ^ (k - m) : ℤ) :=
          congrArg (fun n : ℕ => (n : ℤ)) hxy
        linear_combination hx1 - hy1 + hmodz
      rcases hdvd with ⟨q, hq⟩
      have hcast : (x - y : ZMod (2 ^ k)) = (2 : ZMod (2 ^ k)) ^ (k - m) * (q : ZMod (2 ^ k)) := by
        have h1 : (((x.val : ℤ) - (y.val : ℤ) : ℤ) : ZMod (2 ^ k)) = x - y := by
          push_cast; simp
        rw [← h1, hq]; push_cast; rfl
      have h0 : (2 : ZMod (2 ^ k)) ^ m * (x - y) = 0 := by
        rw [hcast, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm]
        have hk0 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
          change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
          rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
        rw [hk0, zero_mul]
      linear_combination -h0
  obtain ⟨t1, ht1, heq1⟩ := h1 hs hu hu_mod
  obtain ⟨t2, ht2, heq2⟩ := h1 hr hv hv_mod
  rw [heq1, heq2]
  exact isometric_scale _ _ ht1 ht2

/-! ### Radical modulo 2 (`Lemma 6`) and Primitive Values -/

/-- The mod-2 image of the radical `Rad(Q_{a,b})` inside `(ZMod 2)^3`. -/
def radBar (k : ℕ) (hk : 1 ≤ k) (a b : ZMod (2 ^ k)) : Finset (Fin 3 → ZMod 2) :=
  Finset.univ.filter fun w =>
    ∃ z : Fin 3 → ZMod (2 ^ k),
      (∀ i : Fin 3, modPHom 2 k hk (z i) = w i) ∧
      QForm a b z = 0 ∧
      ∀ y : Fin 3 → ZMod (2 ^ k), 2 * BForm a b z y = 0

/-- Values of `Q_{a,b}` on vectors primitive modulo `Rad(Q_{a,b})`. -/
def primValues (k : ℕ) (hk : 1 ≤ k) (a b : ZMod (2 ^ k)) : Finset (ZMod (2 ^ k)) :=
  (Finset.univ.filter fun x : Fin 3 → ZMod (2 ^ k) =>
    (fun i => modPHom 2 k hk (x i)) ∉ radBar k hk a b).image (QForm a b)

lemma radBar_card_preserved {k : ℕ} (hk : 1 ≤ k) {a b c d : ZMod (2 ^ k)}
    (hiso : Isometric a b c d) :
    (radBar k hk a b).card = (radBar k hk c d).card ∧
    primValues k hk a b = primValues k hk c d := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rcases hiso with ⟨M, hM, hQ⟩
  obtain ⟨Minv, hMM, hMinvM, _⟩ := matrix_inv_of_isUnit_det M hM
  have h2B : ∀ x y : Fin 3 → ZMod (2 ^ k),
      2 * BForm a b (M.mulVec x) (M.mulVec y) = 2 * BForm c d x y := by
    intro x y
    have hadd := hQ (x + y)
    rw [Matrix.mulVec_add, QForm_add, QForm_add, hQ x, hQ y] at hadd
    linear_combination hadd
  let f := modPHom 2 k hk
  let Mbar : Matrix (Fin 3) (Fin 3) (ZMod 2) := M.map f
  let Minvbar : Matrix (Fin 3) (Fin 3) (ZMod 2) := Minv.map f
  have hbar_mulVec : ∀ x : Fin 3 → ZMod (2 ^ k),
      (fun i => f (M.mulVec x i)) = Mbar.mulVec (fun i => f (x i)) := by
    intro x; ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Mbar, map_add, map_mul]
  have hbar_inv_mulVec : ∀ x : Fin 3 → ZMod (2 ^ k),
      (fun i => f (Minv.mulVec x i)) = Minvbar.mulVec (fun i => f (x i)) := by
    intro x; ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Minvbar, map_add, map_mul]
  have hMbar_inv : Mbar * Minvbar = 1 := by
    have h1 : (M * Minv).map f = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k))).map f :=
      congrArg (fun A => A.map f) hMM
    rw [Matrix.map_mul] at h1
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hMinvbar_M : Minvbar * Mbar = 1 := by
    have h1 : (Minv * M).map f = (1 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k))).map f :=
      congrArg (fun A => A.map f) hMinvM
    rw [Matrix.map_mul] at h1
    rw [h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrad_iff : ∀ w : Fin 3 → ZMod 2,
      w ∈ radBar k hk c d ↔ Mbar.mulVec w ∈ radBar k hk a b := by
    intro w
    simp only [radBar, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz_mod, hQz, hBz⟩
      refine ⟨M.mulVec z, fun i => ?_, ?_, fun y => ?_⟩
      · have h1 := congrFun (hbar_mulVec z) i
        rw [h1]; congr 1; ext j; exact hz_mod j
      · rw [hQ, hQz]
      · have hy : y = M.mulVec (Minv.mulVec y) := by
          rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
        rw [hy, h2B]; exact hBz (Minv.mulVec y)
    · rintro ⟨z, hz_mod, hQz, hBz⟩
      refine ⟨Minv.mulVec z, fun i => ?_, ?_, fun y => ?_⟩
      · have h1 := congrFun (hbar_inv_mulVec z) i
        rw [h1]
        have h2 : (fun j => f (z j)) = Mbar.mulVec w := funext hz_mod
        rw [h2, Matrix.mulVec_mulVec, hMinvbar_M, Matrix.one_mulVec]
      · rw [← hQ (Minv.mulVec z), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, hQz]
      · rw [← h2B (Minv.mulVec z) y, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
        exact hBz (M.mulVec y)
  constructor
  · symm
    refine Finset.card_bij (fun w _ => Mbar.mulVec w) ?_ ?_ ?_
    · intro w hw; exact (hrad_iff w).mp hw
    · intro w1 _ w2 _ h
      have h1 := congrArg Minvbar.mulVec h
      simpa [Matrix.mulVec_mulVec, hMinvbar_M] using h1
    · intro w hw
      refine ⟨Minvbar.mulVec w, ?_, ?_⟩
      · rw [hrad_iff, Matrix.mulVec_mulVec, hMbar_inv, Matrix.one_mulVec]; exact hw
      · rw [Matrix.mulVec_mulVec, hMbar_inv, Matrix.one_mulVec]
  · ext val
    simp only [primValues, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxnot, rfl⟩
      refine ⟨Minv.mulVec x, ?_, ?_⟩
      · intro hmem
        apply hxnot
        have h1 := (hrad_iff _).mp hmem
        rw [← hbar_mulVec, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] at h1
        exact h1
      · rw [← hQ (Minv.mulVec x), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    · rintro ⟨x, hxnot, rfl⟩
      refine ⟨M.mulVec x, ?_, hQ x⟩
      intro hmem
      apply hxnot
      rw [hbar_mulVec] at hmem
      exact (hrad_iff _).mpr hmem

/-- **Lemma 6(c)**: Explicit description of `radBar` for diagonal `Q_{a,b}` over `ZMod (2 ^ k)`. -/
lemma mem_radBar_iff {k : ℕ} (hk : 2 ≤ k) (a b : ZMod (2 ^ k)) (w : Fin 3 → ZMod 2) :
    w ∈ radBar k (by omega) a b ↔
      let g : Fin 3 → ZMod (2 ^ k) := ![a, b, -(a * b)]
      (∀ i : Fin 3, valP 2 k (g i) ≤ k - 2 → w i = 0) ∧
      (∑ i : Fin 3, if valP 2 k (g i) = k - 1 then w i else 0) = 0 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hk1 : 1 ≤ k := by omega
  let g : Fin 3 → ZMod (2 ^ k) := ![a, b, -(a * b)]
  have hQ_g : ∀ z : Fin 3 → ZMod (2 ^ k), QForm a b z = ∑ i : Fin 3, g i * z i ^ 2 := by
    intro z; simp only [QForm, Fin.sum_univ_three, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, vecTail_cons, vecHead_cons]; ring
  have h2B_g : ∀ z : Fin 3 → ZMod (2 ^ k),
      (∀ y, 2 * BForm a b z y = 0) ↔ ∀ i : Fin 3, 2 * g i * z i = 0 := by
    intro z
    constructor
    · intro h i
      fin_cases i
      · have := h ![1, 0, 0]; simpa [BForm, g, mul_assoc] using this
      · have := h ![0, 1, 0]; simpa [BForm, g, mul_assoc] using this
      · have := h ![0, 0, 1]
        simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons, mul_zero, add_zero, mul_one, zero_sub] at this
        change 2 * (-(a * b)) * z 2 = 0
        linear_combination this
    · intro h y
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons] at h0 h1 h2
      simp only [BForm]
      linear_combination y 0 * h0 + y 1 * h1 + y 2 * h2
  have h2g_val : ∀ (c z : ZMod (2 ^ k)), 2 * c * z = 0 ↔ k - 1 ≤ valP 2 k c + valP 2 k z := by
    intro c z
    have h1 : 2 * c * z = ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - (k - 1)) * (c * z) := by
      rw [show k - (k - 1) = 1 by omega, pow_one, Nat.cast_ofNat, mul_assoc]
    rw [h1, pow_mul_eq_zero_iff Nat.prime_two hk1 (k - 1) (by omega), valP_mul Nat.prime_two hk1]
    omega
  have hmod2_eq : ∀ z : ZMod (2 ^ k), modPHom 2 k hk1 z = 0 ↔ 1 ≤ valP 2 k z := by
    intro z
    rw [← pow_dvd_val_iff_le_valP Nat.prime_two hk1 1 hk1, pow_one]
    unfold modPHom
    conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
  have hval_k1 : ∀ c : ZMod (2 ^ k), valP 2 k c = k - 1 → c = (2 : ZMod (2 ^ k)) ^ (k - 1) := by
    intro c hc
    obtain ⟨u, hu, hcu⟩ := exists_pow_mul_unit Nat.prime_two hk1 c
    rw [hc] at hcu
    have hu_odd : u.val % 2 = 1 := by
      have h1 := (isUnit_zmod_prime_pow_iff Nat.prime_two hk1 u).mp hu
      unfold modPHom at h1
      rw [← ZMod.natCast_zmod_val u, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h1
      omega
    have h2u : ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - 1) * u = (2 : ZMod (2 ^ k)) ^ (k - 1) := by
      have hu' : u = 1 + 2 * ((u.val / 2 : ℕ) : ZMod (2 ^ k)) := by
        have hnat : u.val = 1 + 2 * (u.val / 2) := by omega
        conv_lhs => rw [← ZMod.natCast_zmod_val u, hnat]
        push_cast; rfl
      have h0 : (2 : ZMod (2 ^ k)) ^ (k - 1) * 2 = 0 := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
        change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
        rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
      rw [Nat.cast_ofNat, hu']; linear_combination ((u.val / 2 : ℕ) : ZMod (2 ^ k)) * h0
    rw [hcu, h2u]
  simp only [radBar, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, hz_mod, hQz, hBz⟩
    rw [h2B_g] at hBz
    have h1 : ∀ i : Fin 3, valP 2 k (g i) ≤ k - 2 → w i = 0 := by
      intro i hi
      have hv := (h2g_val (g i) (z i)).mp (hBz i)
      rw [← hz_mod i, hmod2_eq]
      omega
    refine ⟨h1, ?_⟩
    -- Compute `QForm a b z = 2^(k-1) * ∑_{valP g i = k-1} (w i).val`
    have hterm : ∀ i : Fin 3, g i * z i ^ 2 =
        if valP 2 k (g i) = k - 1 then (2 : ZMod (2 ^ k)) ^ (k - 1) * ((w i).val : ZMod (2 ^ k)) else 0 := by
      intro i
      have hgi_le := valP_le 2 k Nat.prime_two hk1 (g i)
      by_cases hle : valP 2 k (g i) ≤ k - 2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        have hv := (h2g_val (g i) (z i)).mp (hBz i)
        have htot : k ≤ valP 2 k (g i * z i ^ 2) := by
          rw [valP_mul Nat.prime_two hk1, sq, valP_mul Nat.prime_two hk1]
          omega
        exact (valP_eq_e_iff Nat.prime_two hk1 _).mp (le_antisymm (valP_le 2 k Nat.prime_two hk1 _) htot)
      · by_cases heq : valP 2 k (g i) = k - 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), hval_k1 (g i) heq]
          have h0 : (2 : ZMod (2 ^ k)) ^ (k - 1) * 2 = 0 := by
            rw [← pow_succ, show k - 1 + 1 = k by omega]
            change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
            rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
          have hzw : (z i).val % 2 = (w i).val := by
            have h1 := congrArg ZMod.val (hz_mod i)
            unfold modPHom at h1
            rw [← ZMod.natCast_zmod_val (z i), map_natCast, ZMod.val_natCast] at h1
            exact h1
          have hmod2 : ∃ q : ℕ, (z i).val ^ 2 = (w i).val + 2 * q := by
            have hlt : (w i).val < 2 := ZMod.val_lt (w i)
            have hsq : (z i).val ^ 2 % 2 = (w i).val := by
              rw [sq, Nat.mul_mod, hzw]; interval_cases (w i).val <;> decide
            have hle' : (w i).val ≤ (z i).val ^ 2 := by
              by_cases hw0 : (w i).val = 0
              · omega
              · have h1 : (w i).val = 1 := by omega
                have hnz : (z i).val ^ 2 ≠ 0 := by omega
                omega
            exact ⟨((z i).val ^ 2 - (w i).val) / 2, by omega⟩
          rcases hmod2 with ⟨q, hq⟩
          have hzsq : z i ^ 2 = ((w i).val : ZMod (2 ^ k)) + 2 * (q : ZMod (2 ^ k)) := by
            have h1 := congrArg (fun n : ℕ => (n : ZMod (2 ^ k))) hq
            simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using h1
          rw [hzsq]; linear_combination (q : ZMod (2 ^ k)) * h0
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
          have hgk : g i = 0 := (valP_eq_e_iff Nat.prime_two hk1 _).mp (by omega)
          rw [hgk, zero_mul]
    rw [hQ_g] at hQz
    have hsum : (2 : ZMod (2 ^ k)) ^ (k - 1) *
        ((∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0 : ℕ) : ZMod (2 ^ k)) = 0 := by
      rw [← hQz, Finset.sum_congr rfl fun i _ => hterm i]
      push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hdvd2 : 2 ∣ ∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0 := by
      have hcast : ((2 ^ (k - 1) * (∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0) : ℕ) :
          ZMod (2 ^ k)) = 0 := by simpa using hsum
      have h1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have h2k : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [h2k] at h1
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide) _)).mp h1
    have hcast2 : ((∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0 : ℕ) : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
    refine Eq.trans ?_ hcast2
    simp only [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  · rintro ⟨hw0, hwsum⟩
    -- Lift `w` directly via `z i = (w i).val : ZMod (2 ^ k)`!
    let z : Fin 3 → ZMod (2 ^ k) := fun i => ((w i).val : ZMod (2 ^ k))
    refine ⟨z, fun i => ?_, ?_, ?_⟩
    · simp [z, modPHom]
    · rw [hQ_g]
      have h0 : (2 : ZMod (2 ^ k)) ^ (k - 1) * 2 = 0 := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
        change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
        rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
      have hterm : ∀ i : Fin 3, g i * z i ^ 2 =
          if valP 2 k (g i) = k - 1 then (2 : ZMod (2 ^ k)) ^ (k - 1) * ((w i).val : ZMod (2 ^ k)) else 0 := by
        intro i
        have hgi_le := valP_le 2 k Nat.prime_two hk1 (g i)
        by_cases hle : valP 2 k (g i) ≤ k - 2
        · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          have : z i = 0 := by simp [z, hw0 i hle]
          rw [this, zero_pow (by decide), mul_zero]
        · by_cases heq : valP 2 k (g i) = k - 1
          · rw [ite_eq_left_of_eq_true _ _ (eq_true heq), hval_k1 (g i) heq]
            have hlt : (w i).val < 2 := ZMod.val_lt (w i)
            have hsq : ((w i).val : ZMod (2 ^ k)) ^ 2 = ((w i).val : ZMod (2 ^ k)) := by
              interval_cases (w i).val <;> simp
            simp only [z, hsq]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
            have hgk : g i = 0 := (valP_eq_e_iff Nat.prime_two hk1 _).mp (by omega)
            rw [hgk, zero_mul]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      have hdvd2 : 2 ∣ ∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0 := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        have heq : (∑ i : Fin 3, (if valP 2 k (g i) = k - 1 then ((w i).val : ZMod 2) else 0)) =
            ∑ i : Fin 3, if valP 2 k (g i) = k - 1 then w i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        simpa [apply_ite] using heq.trans hwsum
      rcases hdvd2 with ⟨q, hq⟩
      have hsum_eq : ∑ i : Fin 3, (if valP 2 k (g i) = k - 1 then
            (2 : ZMod (2 ^ k)) ^ (k - 1) * ((w i).val : ZMod (2 ^ k)) else 0) =
          (2 : ZMod (2 ^ k)) ^ (k - 1) *
            ((∑ i : Fin 3, if valP 2 k (g i) = k - 1 then (w i).val else 0 : ℕ) : ZMod (2 ^ k)) := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [hsum_eq, hq]; push_cast; linear_combination (q : ZMod (2 ^ k)) * h0
    · rw [h2B_g]
      intro i
      by_cases hle : valP 2 k (g i) ≤ k - 2
      · have : z i = 0 := by simp [z, hw0 i hle]
        rw [this, mul_zero]
      · rw [h2g_val]; omega

/-- **Lemma 6(c) cardinality**: `(radBar k hk a b).card = 2 ^ (n0 + (n1 - 1))`. -/
lemma card_radBar {k : ℕ} (hk : 2 ≤ k) (a b : ZMod (2 ^ k)) :
    let g : Fin 3 → ZMod (2 ^ k) := ![a, b, -(a * b)]
    let n0 := (Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k).card
    let n1 := (Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k - 1).card
    (radBar k (by omega) a b).card = 2 ^ (n0 + (n1 - 1)) := by
  let g : Fin 3 → ZMod (2 ^ k) := ![a, b, -(a * b)]
  have hmem : ∀ w : Fin 3 → ZMod 2,
      w ∈ radBar k (by omega) a b ↔
        (∀ i : Fin 3, valP 2 k (g i) ≤ k - 2 → w i = 0) ∧
        (∑ i : Fin 3, if valP 2 k (g i) = k - 1 then w i else 0) = 0 :=
    mem_radBar_iff hk a b
  -- Classify each of the 3 indices `i ∈ {0, 1, 2}` into `c i ∈ {0 (≤ k-2), 1 (= k-1), 2 (= k)}`
  let c : Fin 3 → Fin 3 := fun i =>
    if valP 2 k (g i) = k then 2 else if valP 2 k (g i) = k - 1 then 1 else 0
  have hle : ∀ i : Fin 3, valP 2 k (g i) ≤ k := fun i => valP_le 2 k Nat.prime_two (by omega) (g i)
  have hiff_c : ∀ w : Fin 3 → ZMod 2,
      w ∈ radBar k (by omega) a b ↔
        (∀ i : Fin 3, c i = 0 → w i = 0) ∧
        (∑ i : Fin 3, if c i = 1 then w i else 0) = 0 := by
    intro w
    rw [hmem]
    have hc0 : ∀ i : Fin 3, c i = 0 ↔ valP 2 k (g i) ≤ k - 2 := by
      intro i; have := hle i; dsimp only [c]; split_ifs <;> omega
    have hc1 : ∀ i : Fin 3, c i = 1 ↔ valP 2 k (g i) = k - 1 := by
      intro i; have := hle i; dsimp only [c]; split_ifs <;> omega
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i ((hc0 i).mp hi), ?_⟩
      exact Eq.trans (Finset.sum_congr rfl fun i _ => by simp only [hc1 i]) h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun i hi => h1 i ((hc0 i).mpr hi), ?_⟩
      exact Eq.trans (Finset.sum_congr rfl fun i _ => by simp only [hc1 i]) h2
  have hn0 : (Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k).card =
      (Finset.univ.filter fun i : Fin 3 => c i = 2).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    have := hle i; split_ifs <;> omega
  have hn1 : (Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k - 1).card =
      (Finset.univ.filter fun i : Fin 3 => c i = 1).card := by
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
    have := hle i; split_ifs <;> omega
  have hset : radBar k (by omega) a b =
      Finset.univ.filter (fun w : Fin 3 → ZMod 2 =>
        (∀ i : Fin 3, c i = 0 → w i = 0) ∧ (∑ i : Fin 3, if c i = 1 then w i else 0) = 0) := by
    ext w; rw [hiff_c]; simp
  dsimp only
  rw [hset, hn0, hn1]
  -- Now purely a finite check over `c : Fin 3 → Fin 3` (only 27 cases)!
  generalize c = c'
  revert c'
  decide

/-! ### Overlap Lemma (`Lemma 8`) and Family Separation (`Proposition 9`) -/

/-- **Lemma 8 (`lem:solap`)**: `H(2^(k-1), 0) ≅ H(2^(k-1), 2^(k-1))` over `ZMod (2 ^ k)` (`k ≥ 2`). -/
lemma isometric_overlap (k : ℕ) (hk : 2 ≤ k) :
    Isometric ((2 : ZMod (2 ^ k)) ^ (k - 1)) 0
      ((2 : ZMod (2 ^ k)) ^ (k - 1)) ((2 : ZMod (2 ^ k)) ^ (k - 1)) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  let M : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k)) :=
    Matrix.of ![![1, 1, 0], ![0, 1, 0], ![0, 0, 1]]
  have h2 : 2 * (2 : ZMod (2 ^ k)) ^ (k - 1) = 0 := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
    change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
  have hsq : (2 : ZMod (2 ^ k)) ^ (k - 1) * (2 : ZMod (2 ^ k)) ^ (k - 1) = 0 := by
    rw [← pow_add]
    have : ((2 ^ ((k - 1) + (k - 1)) : ℕ) : ZMod (2 ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
    simpa using this
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = 1 := by rw [Matrix.det_fin_three]; simp [M]
    rw [hdet]; exact isUnit_one
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
      vecHead_cons]
    linear_combination (ξ 0 * ξ 1) * h2 + (ξ 2 ^ 2) * hsq

/-- Kernel of `2 * BForm` modulo `2 ^ (m + 1)` (equivalent to `BForm ≡ 0 mod 2^m` for `m ≤ k - 1`). -/
def kernelSet2 (k m : ℕ) (a b : ZMod (2 ^ k)) : Finset (Fin 3 → ZMod (2 ^ k)) :=
  Finset.univ.filter fun x =>
    ∀ y : Fin 3 → ZMod (2 ^ k), (2 : ZMod (2 ^ k)) ^ (k - 1 - m) * (2 * BForm a b x y) = 0

private lemma card_kernelSet2 {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : m ≤ k - 1)
    (a b : ZMod (2 ^ k)) :
    (kernelSet2 k m a b).card =
      2 ^ (3 * (k - m) + min m (valP 2 k a) + min m (valP 2 k b) +
        min m (valP 2 k (a * b))) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hk1 : 1 ≤ k := by omega
  have hpow : (2 : ZMod (2 ^ k)) ^ (k - 1 - m) * 2 = (2 : ZMod (2 ^ k)) ^ (k - m) := by
    rw [← pow_succ]; congr 1; omega
  have hiff : ∀ x : Fin 3 → ZMod (2 ^ k),
      x ∈ kernelSet2 k m a b ↔
        (2 : ZMod (2 ^ k)) ^ (k - m) * (a * x 0) = 0 ∧
        (2 : ZMod (2 ^ k)) ^ (k - m) * (b * x 1) = 0 ∧
        (2 : ZMod (2 ^ k)) ^ (k - m) * ((a * b) * x 2) = 0 := by
    intro x
    simp only [kernelSet2, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmul : ∀ y, (2 : ZMod (2 ^ k)) ^ (k - 1 - m) * (2 * BForm a b x y) =
        (2 : ZMod (2 ^ k)) ^ (k - m) * BForm a b x y := fun y => by rw [← mul_assoc, hpow]
    simp_rw [hmul]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h ![1, 0, 0]; simpa [BForm] using this
      · have := h ![0, 1, 0]; simpa [BForm] using this
      · have := h ![0, 0, 1]
        simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons, mul_zero, add_zero, mul_one, zero_sub,
          mul_neg, neg_eq_zero] at this
        simpa [mul_assoc] using this
    · rintro ⟨h0, h1, h2⟩ y
      simp only [BForm]
      linear_combination y 0 * h0 + y 1 * h1 - y 2 * h2
  let S0 := Finset.univ.filter fun t : ZMod (2 ^ k) => ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - m) * (a * t) = 0
  let S1 := Finset.univ.filter fun t : ZMod (2 ^ k) => ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - m) * (b * t) = 0
  let S2 := Finset.univ.filter fun t : ZMod (2 ^ k) => ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - m) * ((a * b) * t) = 0
  have heq : kernelSet2 k m a b = Fintype.piFinset (![S0, S1, S2]) := by
    ext x
    rw [hiff, Fintype.mem_piFinset, forall_fin_three]
    simp [S0, S1, S2]
  rw [heq, Fintype.card_piFinset, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
    vecHead_cons]
  rw [card_mul_eq_zero_zmod Nat.prime_two hk1 m (by omega) a,
    card_mul_eq_zero_zmod Nat.prime_two hk1 m (by omega) b,
    card_mul_eq_zero_zmod Nat.prime_two hk1 m (by omega) (a * b), ← pow_add, ← pow_add]
  congr 1; omega

/-- **Proposition 9 (`prop:familias`)**: Isometric pairs over `ZMod (2 ^ k)` (`k ≥ 2`) with
ordered valuations `s ≤ r` belong to the same family `(s, r)`, except that `(k - 1, k - 1)`
and `(k - 1, k)` form a single class. -/
theorem family_eq_of_isometric_two_pow {k : ℕ} (hk : 2 ≤ k) {a b c d : ZMod (2 ^ k)}
    (hab : valP 2 k a ≤ valP 2 k b) (hcd : valP 2 k c ≤ valP 2 k d)
    (hiso : Isometric a b c d) :
    (valP 2 k a = valP 2 k c ∧ valP 2 k b = valP 2 k d) ∨
    (valP 2 k a = k - 1 ∧ valP 2 k c = k - 1 ∧ k - 1 ≤ valP 2 k b ∧ k - 1 ≤ valP 2 k d) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hk1 : 1 ≤ k := by omega
  have hsum_eq : ∀ m ≤ k - 1,
      min m (valP 2 k a) + min m (valP 2 k b) + min m (valP 2 k (a * b)) =
      min m (valP 2 k c) + min m (valP 2 k d) + min m (valP 2 k (c * d)) := by
    intro m hm
    rcases hiso with ⟨M, hM, hQ⟩
    obtain ⟨Minv, hMM, hMinvM, _⟩ := matrix_inv_of_isUnit_det M hM
    have h2B : ∀ x y, 2 * BForm a b (M.mulVec x) (M.mulVec y) = 2 * BForm c d x y := by
      intro x y; have h := hQ (x + y); rw [Matrix.mulVec_add, QForm_add, QForm_add, hQ, hQ] at h
      linear_combination h
    have hcard : (kernelSet2 k m c d).card = (kernelSet2 k m a b).card := by
      refine Finset.card_bij (fun x _ => M.mulVec x) ?_ ?_ ?_
      · intro x hx
        simp only [kernelSet2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro y
        have hy : y = M.mulVec (Minv.mulVec y) := by
          rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
        rw [hy, h2B]; exact hx (Minv.mulVec y)
      · intro x1 _ x2 _ h
        have h1 := congrArg Minv.mulVec h
        simpa [Matrix.mulVec_mulVec, hMinvM] using h1
      · intro y hy
        refine ⟨Minv.mulVec y, ?_, ?_⟩
        · simp only [kernelSet2, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro z
          rw [← h2B (Minv.mulVec y) z, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
          exact hy (M.mulVec z)
        · rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [card_kernelSet2 hk hm, card_kernelSet2 hk hm] at hcard
    have hexp := Nat.pow_right_injective (by decide : 2 ≤ 2) hcard
    omega
  have hae := valP_le 2 k Nat.prime_two hk1 a
  have hbe := valP_le 2 k Nat.prime_two hk1 b
  have hce := valP_le 2 k Nat.prime_two hk1 c
  have hde := valP_le 2 k Nat.prime_two hk1 d
  have habm : valP 2 k (a * b) = min (valP 2 k a + valP 2 k b) k := valP_mul Nat.prime_two hk1 a b
  have hcdm : valP 2 k (c * d) = min (valP 2 k c + valP 2 k d) k := valP_mul Nat.prime_two hk1 c d
  -- First show `min (valP a) (k - 1) = min (valP c) (k - 1)` and `min (valP b) (k - 1) = min (valP d) (k - 1)`
  have hs_trunc : min (valP 2 k a) (k - 1) = min (valP 2 k c) (k - 1) := by
    by_contra hne
    wlog hlt : min (valP 2 k a) (k - 1) < min (valP 2 k c) (k - 1) generalizing a b c d
    · exact this hcd hab hiso.symm (fun m hm => (hsum_eq m hm).symm) hce hde hae hbe hcdm habm
        (Ne.symm hne) (by omega)
    have h1 := hsum_eq (valP 2 k a + 1) (by omega)
    rw [habm, hcdm] at h1
    omega
  have hr_trunc : min (valP 2 k b) (k - 1) = min (valP 2 k d) (k - 1) := by
    by_contra hne
    wlog hlt : min (valP 2 k b) (k - 1) < min (valP 2 k d) (k - 1) generalizing a b c d
    · exact this hcd hab hiso.symm (fun m hm => (hsum_eq m hm).symm) hce hde hae hbe hcdm habm
        hs_trunc.symm (Ne.symm hne) (by omega)
    have h1 := hsum_eq (valP 2 k b + 1) (by omega)
    rw [habm, hcdm] at h1
    omega
  -- Also `radBar` cardinality is preserved!
  have hrad := (radBar_card_preserved hk1 hiso).1
  rw [card_radBar hk a b, card_radBar hk c d] at hrad
  have hrad_exp :
      let g1 : Fin 3 → ZMod (2 ^ k) := ![a, b, -(a * b)]
      let g2 : Fin 3 → ZMod (2 ^ k) := ![c, d, -(c * d)]
      (Finset.univ.filter fun i : Fin 3 => valP 2 k (g1 i) = k).card +
        ((Finset.univ.filter fun i : Fin 3 => valP 2 k (g1 i) = k - 1).card - 1) =
      (Finset.univ.filter fun i : Fin 3 => valP 2 k (g2 i) = k).card +
        ((Finset.univ.filter fun i : Fin 3 => valP 2 k (g2 i) = k - 1).card - 1) :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hrad
  have hval_neg : ∀ x : ZMod (2 ^ k), valP 2 k (-x) = valP 2 k x := by
    intro x
    have : -x = (-1 : ZMod (2 ^ k)) * x := by ring
    rw [this, valP_mul Nat.prime_two hk1]
    have hneg1 : valP 2 k (-1 : ZMod (2 ^ k)) = 0 := by
      simpa using valP_pow_mul_unit Nat.prime_two hk1 0 (Nat.zero_le k) isUnit_one.neg
    rw [hneg1, zero_add, min_eq_left (valP_le 2 k Nat.prime_two hk1 x)]
  -- Also `a * b = 0 ↔ c * d = 0` from Lagrange identity!
  have hab_zero_iff : a * b = 0 ↔ c * d = 0 := by
    have hdir : ∀ {a0 b0 c0 d0 : ZMod (2 ^ k)}, Isometric a0 b0 c0 d0 → a0 * b0 = 0 → c0 * d0 = 0 := by
      rintro a0 b0 c0 d0 ⟨M, _, hQ⟩ h0
      let x : Fin 3 → ZMod (2 ^ k) := fun i => M i 0
      let y : Fin 3 → ZMod (2 ^ k) := fun i => M i 1
      have hx : QForm a0 b0 x = c0 := by
        have := hQ ![1, 0, 0]
        have hm : M.mulVec ![1, 0, 0] = x := by
          ext i; simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hm] at this; simpa [QForm] using this
      have hy : QForm a0 b0 y = d0 := by
        have := hQ ![0, 1, 0]
        have hm : M.mulVec ![0, 1, 0] = y := by
          ext i; simp [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hm] at this; simpa [QForm] using this
      have h2B : 2 * BForm a0 b0 x y = 0 := by
        have h1 := hQ ![1, 1, 0]
        have hm : M.mulVec ![1, 1, 0] = x + y := by
          ext i; simp [x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hm, QForm_add, hx, hy] at h1
        simp only [QForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons] at h1
        linear_combination h1
      have hB2 := (two_mul_eq_zero_imp Nat.prime_two hk1 (fun _ => hk) h2B).1
      have hL := lagrange_QStar a0 b0 x y
      rw [hx, hy, hB2, sub_zero, h0, zero_mul] at hL
      exact hL
    exact ⟨hdir hiso, hdir hiso.symm⟩
  -- Helper to compute `n0 + (n1 - 1)` directly from `(s, r)`!
  have hrho_val : ∀ (x y : ZMod (2 ^ k)),
      let g : Fin 3 → ZMod (2 ^ k) := ![x, y, -(x * y)]
      (Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k).card +
        ((Finset.univ.filter fun i : Fin 3 => valP 2 k (g i) = k - 1).card - 1) =
      ((if valP 2 k x = k then 1 else 0) + (if valP 2 k y = k then 1 else 0) +
        (if valP 2 k (x * y) = k then 1 else 0)) +
      (((if valP 2 k x = k - 1 then 1 else 0) + (if valP 2 k y = k - 1 then 1 else 0) +
        (if valP 2 k (x * y) = k - 1 then 1 else 0)) - 1) := by
    intro x y
    have hcard3 : ∀ P : Fin 3 → Prop, [DecidablePred P] →
        (Finset.univ.filter P).card = (if P 0 then 1 else 0) + (if P 1 then 1 else 0) + (if P 2 then 1 else 0) := by
      intro P _
      rw [Finset.card_filter, Fin.sum_univ_three]
    dsimp only
    rw [hcard3, hcard3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
      vecHead_cons, hval_neg]
    rfl
  dsimp only at hrad_exp
  rw [hrho_val a b, hrho_val c d, habm, hcdm] at hrad_exp
  -- Now pure `omega` case split on `valP 2 k a`, `valP 2 k b`, `valP 2 k c`, `valP 2 k d`!
  by_cases hbr : valP 2 k b < k - 1
  · left; omega
  · by_cases hsle : valP 2 k a ≤ k - 2
    · left
      have hsc : valP 2 k a = valP 2 k c := by omega
      refine ⟨hsc, ?_⟩
      by_cases hs0 : valP 2 k a = 0
      · have hc0 : valP 2 k c = 0 := by omega
        have hab0 : valP 2 k (a * b) = k ↔ valP 2 k (c * d) = k := by
          rw [valP_eq_e_iff Nat.prime_two hk1, valP_eq_e_iff Nat.prime_two hk1]
          exact hab_zero_iff
        rw [habm, hcdm] at hab0
        omega
      · -- `1 ≤ s ≤ k - 2`: `radBar` separates `(s, k - 1)` (`ρ = 1`) from `(s, k)` (`ρ = 2`)!
        have hb_cases : valP 2 k b = k - 1 ∨ valP 2 k b = k := by omega
        have hd_cases : valP 2 k d = k - 1 ∨ valP 2 k d = k := by omega
        have hne_k : valP 2 k c ≠ k := by omega
        have hne_k1 : valP 2 k c ≠ k - 1 := by omega
        have hkk1 : k ≠ k - 1 := by omega
        have hk1k : k - 1 ≠ k := by omega
        rw [hsc] at hrad_exp
        rcases hb_cases with hb | hb <;> rcases hd_cases with hd | hd
        · omega
        · rw [hb, hd, show min (valP 2 k c + (k - 1)) k = k by omega,
            show min (valP 2 k c + k) k = k by omega] at hrad_exp
          simp only [hne_k, hne_k1, hkk1, hk1k, ↓reduceIte] at hrad_exp
          omega
        · rw [hb, hd, show min (valP 2 k c + (k - 1)) k = k by omega,
            show min (valP 2 k c + k) k = k by omega] at hrad_exp
          simp only [hne_k, hne_k1, hkk1, hk1k, ↓reduceIte] at hrad_exp
          omega
        · omega
    · -- `k - 1 ≤ s` and `k - 1 ≤ s'`: `(k, k)` has `ρ = 3`, while `(k-1, k-1)` and `(k-1, k)` have `ρ = 2`!
      have hkk1 : k ≠ k - 1 := by omega
      have hk1k : k - 1 ≠ k := by omega
      by_cases hak : valP 2 k a = k
      · left
        have hbk : valP 2 k b = k := by omega
        have hc_cases : valP 2 k c = k - 1 ∨ valP 2 k c = k := by omega
        have hd_cases : valP 2 k d = k - 1 ∨ valP 2 k d = k := by omega
        rcases hc_cases with hc | hc <;> rcases hd_cases with hd | hd
        · rw [hak, hbk, hc, hd, show min (k + k) k = k by omega,
            show min (k - 1 + (k - 1)) k = k by omega] at hrad_exp
          simp only [hkk1, hk1k, ↓reduceIte] at hrad_exp; omega
        · rw [hak, hbk, hc, hd, show min (k + k) k = k by omega,
            show min (k - 1 + k) k = k by omega] at hrad_exp
          simp only [hkk1, hk1k, ↓reduceIte] at hrad_exp; omega
        · omega
        · omega
      · by_cases hck : valP 2 k c = k
        · left
          have hdk : valP 2 k d = k := by omega
          have ha1 : valP 2 k a = k - 1 := by omega
          have hb_cases : valP 2 k b = k - 1 ∨ valP 2 k b = k := by omega
          rcases hb_cases with hb | hb
          · rw [ha1, hb, hck, hdk, show min (k + k) k = k by omega,
              show min (k - 1 + (k - 1)) k = k by omega] at hrad_exp
            simp only [hkk1, hk1k, ↓reduceIte] at hrad_exp; omega
          · rw [ha1, hb, hck, hdk, show min (k + k) k = k by omega,
              show min (k - 1 + k) k = k by omega] at hrad_exp
            simp only [hkk1, hk1k, ↓reduceIte] at hrad_exp; omega
        · right; omega

/-! ### Binary move (`Lemma 10`) and the 5 moves A, B, C, D, S (`Lemma 11`) -/

/-- **Lemma 10 (`lem:bin`)** applied to coordinates `(0, 1)` of `QForm`:
if `x` is odd and `w = u * x^2 + 2^g * v * y^2` is odd (`r = s + g`), then
`⟨2^s u, 2^r v, -2^(s+r) uv⟩ ≃ ⟨2^s w, 2^r (u v w), -2^(s+r) (u v w^2)⟩ ≃ ⟨2^s w, 2^r (u v w), -2^(s+r) (u v)⟩`.
Here `w` is a unit, so scaling coordinate `2` by `w⁻¹` restores `-a' b' = -2^(s+r) u v w^2` directly
without changing `w` — wait: `a' = 2^s w`, `b' = 2^r u v w`, `-a' b' = -2^(s+r) u v w^2`!
So scaling coordinate `2` by `w` literally matches `-a' b'` on the nose! -/
lemma binary_move_C {k : ℕ} (_hk : 1 ≤ k) {s d : ℕ} {u v x y : ZMod (2 ^ k)}
    (_hu : IsUnit u) (_hv : IsUnit v)
    (hw : IsUnit (u * x ^ 2 + (2 : ZMod (2 ^ k)) ^ d * v * y ^ 2)) :
    let w := u * x ^ 2 + (2 : ZMod (2 ^ k)) ^ d * v * y ^ 2
    Isometric ((2 : ZMod (2 ^ k)) ^ s * u) ((2 : ZMod (2 ^ k)) ^ (s + d) * v)
      ((2 : ZMod (2 ^ k)) ^ s * w) ((2 : ZMod (2 ^ k)) ^ (s + d) * (u * v * w)) := by
  let w := u * x ^ 2 + (2 : ZMod (2 ^ k)) ^ d * v * y ^ 2
  let M : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k)) :=
    Matrix.of ![![x, -((2 : ZMod (2 ^ k)) ^ d * v * y), 0], ![y, u * x, 0], ![0, 0, w]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = w ^ 2 := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecTail_cons, vecHead_cons]
      dsimp only [w]; ring
    rw [hdet]; exact hw.pow 2
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
      vecHead_cons, pow_add]
    dsimp only [w]; ring

/-- **Move A** (binary move on `(b, -a b)` with gap `s`):
if `w = 1 - 2^s u y^2` is a unit, then `⟨2^s u, 2^r v, -2^(s+r) uv⟩ ≃ ⟨2^s u, 2^r (v w), -2^(s+r) (u v w)⟩`! -/
lemma binary_move_A {k : ℕ} (_hk : 1 ≤ k) {s r : ℕ} {u v y : ZMod (2 ^ k)}
    (hw : IsUnit (1 - (2 : ZMod (2 ^ k)) ^ s * u * y ^ 2)) :
    let w := 1 - (2 : ZMod (2 ^ k)) ^ s * u * y ^ 2
    Isometric ((2 : ZMod (2 ^ k)) ^ s * u) ((2 : ZMod (2 ^ k)) ^ r * v)
      ((2 : ZMod (2 ^ k)) ^ s * u) ((2 : ZMod (2 ^ k)) ^ r * (v * w)) := by
  let w := 1 - (2 : ZMod (2 ^ k)) ^ s * u * y ^ 2
  -- Basis on coords (1, 2): `e1' = e1 + y e2`, `e2' = 2^s u y e1 + e2`; det = `1 - 2^s u y^2 = w`!
  -- Check: `Q(e1') = 2^r v (1 - 2^s u y^2) = 2^r v w`,
  -- `Q(e2') = 2^r v (2^s u y)^2 - 2^(s+r) u v = -2^(s+r) u v (1 - 2^s u y^2) = -2^(s+r) u v w`!
  -- Cross term: `2^r v (2^s u y) - 2^(s+r) u v y = 0`!
  let M : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k)) :=
    Matrix.of ![![1, 0, 0], ![0, 1, (2 : ZMod (2 ^ k)) ^ s * u * y], ![0, y, 1]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = w := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecTail_cons, vecHead_cons]
      dsimp only [w]; ring
    rw [hdet]; exact hw
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
      vecHead_cons]
    ring

/-- **Move B** (binary move on `(a, -a b)` with gap `r`, obtained by conjugating Move A with swap!). -/
lemma binary_move_B {k : ℕ} (hk : 1 ≤ k) {s r : ℕ} {u v y : ZMod (2 ^ k)}
    (hw : IsUnit (1 - (2 : ZMod (2 ^ k)) ^ r * v * y ^ 2)) :
    let w := 1 - (2 : ZMod (2 ^ k)) ^ r * v * y ^ 2
    Isometric ((2 : ZMod (2 ^ k)) ^ s * u) ((2 : ZMod (2 ^ k)) ^ r * v)
      ((2 : ZMod (2 ^ k)) ^ s * (u * w)) ((2 : ZMod (2 ^ k)) ^ r * v) := by
  exact (isometric_swap _ _).trans ((binary_move_A hk hw).trans (isometric_swap _ _))

/-- **Move D** (when `s = 0`, exchange coordinates `1` and `2` and scale coord `2` by unit `u`):
`(u, 2^r v) ≃ (u, 2^r (-u v))`. -/
lemma move_D {k : ℕ} {r : ℕ} {u : ZMod (2 ^ k)} (hu : IsUnit u) (v : ZMod (2 ^ k)) :
    Isometric u ((2 : ZMod (2 ^ k)) ^ r * v) u ((2 : ZMod (2 ^ k)) ^ r * (-(u * v))) := by
  let M : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ k)) :=
    Matrix.of ![![1, 0, 0], ![0, 0, u], ![0, 1, 0]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = -u := by rw [Matrix.det_fin_three]; simp [M]
    rw [hdet]; exact hu.neg
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons,
      vecHead_cons]
    ring

/-! ### Explicit mod-8 wrappers for Moves A, B, C, D, S (`Lemma 11`) -/

/-- Helper: odd residue in `ZMod (2 ^ k)` is a unit. -/
lemma isUnit_of_odd_nat {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : n % 2 = 1) :
    IsUnit (n : ZMod (2 ^ k)) := by
  rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
  unfold modPHom
  rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  omega

/-- Helper: if `u, v` are odd (`u % 2 = 1, v % 2 = 1`), Move A in mod-8 form. -/
lemma move_A_mod8 {k : ℕ} (hk : 1 ≤ k) {s r : ℕ} (hs : s ≤ k) (hr : r ≤ k)
    {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    ((s = 0 ∨ s = 2) →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * ((v + 4 : ℕ) : ZMod (2 ^ k)))) ∧
    (s = 1 →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * (((v * (17 - 2 * (u % 8))) % 8 : ℕ) : ZMod (2 ^ k)))) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hu_u : IsUnit (u : ZMod (2 ^ k)) := isUnit_of_odd_nat hk hu
  have hv_u : IsUnit (v : ZMod (2 ^ k)) := isUnit_of_odd_nat hk hv
  have hmod_le : ∀ m : ℕ, 2 ^ min 3 (k - m) ∣ 8 := fun m => by
    have : min 3 (k - m) ≤ 3 := min_le_left _ _
    exact Nat.pow_dvd_pow 2 this
  have hcongr_v : ∀ (w1 w2 : ZMod (2 ^ k)), IsUnit w1 →
      w1.val % 8 = w2.val % 8 →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * w1)
        ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * w2) := fun w1 w2 hw1 h8 =>
    isometric_of_mod_prec hk hs hr hu_u hw1 rfl (by
      rw [← Nat.mod_mod_of_dvd w1.val (hmod_le r), ← Nat.mod_mod_of_dvd w2.val (hmod_le r), h8])
  constructor
  · intro hs02
    rcases hs02 with rfl | rfl
    · -- `s = 0`: apply `binary_move_A` with `y = 2`, giving factor `1 - 4 u ≡ 5 (mod 8)`!
      have hw : IsUnit (1 - (2 : ZMod (2 ^ k)) ^ 0 * (u : ZMod (2 ^ k)) * (2 : ZMod (2 ^ k)) ^ 2) := by
        rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
        unfold modPHom
        simp only [pow_zero, one_mul, map_sub, map_one, map_mul, map_pow, map_natCast, map_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by decide), mul_zero, sub_zero]; exact one_ne_zero
      refine (binary_move_A hk (y := 2) hw).trans (hcongr_v _ _ (hv_u.mul hw) ?_)
      have h1 : (v : ZMod (2 ^ k)) * (1 - (2 : ZMod (2 ^ k)) ^ 0 * (u : ZMod (2 ^ k)) * 2 ^ 2) =
          (v : ZMod (2 ^ k)) - 4 * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) := by ring
      rw [h1]
      -- Compare mod 8 via `ZMod.castHom` when `k ≥ 3`, or directly when `k ≤ 3`
      by_cases hk3 : 3 ≤ k
      · have h8dvd : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk3
        have hf : ∀ x : ZMod (2 ^ k), x.val % 8 = (ZMod.castHom h8dvd (ZMod 8) x).val := fun x => by
          conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
        rw [hf, hf]
        congr 1
        simp only [map_sub, map_add, map_mul, map_natCast, map_ofNat, Nat.cast_add]
        rcases zmod8_odd_cases hu with h1' | h1' | h1' | h1' <;>
          rcases zmod8_odd_cases hv with h2' | h2' | h2' | h2' <;>
          rw [h1', h2'] <;> decide
      · have h4 : (4 : ZMod (2 ^ k)) = 0 := by
          have h2k : 2 ^ k ∣ 4 := by
            have : k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl <;> decide
          exact (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr h2k
        have heq : (v : ZMod (2 ^ k)) - 4 * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) =
            ((v + 4 : ℕ) : ZMod (2 ^ k)) := by
          push_cast; rw [h4]; ring
        rw [heq]
    · -- `s = 2`: apply `binary_move_A` with `y = 1`, giving factor `1 - 4 u ≡ 5 (mod 8)`!
      have hw : IsUnit (1 - (2 : ZMod (2 ^ k)) ^ 2 * (u : ZMod (2 ^ k)) * (1 : ZMod (2 ^ k)) ^ 2) := by
        rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
        unfold modPHom
        simp only [one_pow, mul_one, map_sub, map_one, map_mul, map_pow, map_natCast, map_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by decide), zero_mul, sub_zero]; exact one_ne_zero
      refine (binary_move_A hk (y := 1) hw).trans (hcongr_v _ _ (hv_u.mul hw) ?_)
      have h1 : (v : ZMod (2 ^ k)) * (1 - (2 : ZMod (2 ^ k)) ^ 2 * (u : ZMod (2 ^ k)) * 1 ^ 2) =
          (v : ZMod (2 ^ k)) - 4 * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) := by ring
      rw [h1]
      by_cases hk3 : 3 ≤ k
      · have h8dvd : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk3
        have hf : ∀ x : ZMod (2 ^ k), x.val % 8 = (ZMod.castHom h8dvd (ZMod 8) x).val := fun x => by
          conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
        rw [hf, hf]
        congr 1
        simp only [map_sub, map_add, map_mul, map_natCast, map_ofNat, Nat.cast_add]
        rcases zmod8_odd_cases hu with h1' | h1' | h1' | h1' <;>
          rcases zmod8_odd_cases hv with h2' | h2' | h2' | h2' <;>
          rw [h1', h2'] <;> decide
      · have h4 : (4 : ZMod (2 ^ k)) = 0 := by
          have h2k : 2 ^ k ∣ 4 := by
            have : k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl <;> decide
          exact (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr h2k
        have heq : (v : ZMod (2 ^ k)) - 4 * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) =
            ((v + 4 : ℕ) : ZMod (2 ^ k)) := by
          push_cast; rw [h4]; ring
        rw [heq]
  · rintro rfl
    -- `s = 1`: apply `binary_move_A` with `y = 1`, giving `v * (1 - 2 u)`!
    have hw : IsUnit (1 - (2 : ZMod (2 ^ k)) ^ 1 * (u : ZMod (2 ^ k)) * (1 : ZMod (2 ^ k)) ^ 2) := by
      rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
      unfold modPHom
      simp only [pow_one, one_pow, mul_one, map_sub, map_one, map_mul, map_natCast, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, sub_zero]; exact one_ne_zero
    refine (binary_move_A hk (y := 1) hw).trans (hcongr_v _ _ (hv_u.mul hw) ?_)
    have h1 : (v : ZMod (2 ^ k)) * (1 - (2 : ZMod (2 ^ k)) ^ 1 * (u : ZMod (2 ^ k)) * 1 ^ 2) =
        (v : ZMod (2 ^ k)) * (1 - 2 * (u : ZMod (2 ^ k))) := by ring
    rw [h1]
    by_cases hk3 : 3 ≤ k
    · have h8dvd : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk3
      have hf : ∀ x : ZMod (2 ^ k), x.val % 8 = (ZMod.castHom h8dvd (ZMod 8) x).val := fun x => by
        conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
      rw [hf, hf]
      congr 1
      simp only [map_mul, map_sub, map_one, map_natCast, map_ofNat]
      have h9 : (17 - 2 * (u % 8) : ℕ) + 2 * (u % 8) = 17 := by omega
      have hsub8 : (((17 - 2 * (u % 8) : ℕ) : ZMod 8)) = 1 - 2 * (u : ZMod 8) := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod 8)) h9
        push_cast at hcast
        rw [natCast_mod_eq_zmod 8 u] at hcast
        have h91 : (17 : ZMod 8) = 1 := rfl
        rw [h91] at hcast
        linear_combination hcast
      rw [natCast_mod_eq_zmod 8, Nat.cast_mul, hsub8]
    · -- `k = 1` or `k = 2`: `2^k ∣ 8`, check directly in `ZMod (2^k)`
      have h2k : k = 1 ∨ k = 2 := by omega
      rcases h2k with rfl | rfl
      · have : ∀ x y : ZMod 2, (x.val % 8 = y.val % 8 ↔ x = y) := by decide
        rw [this]
        have hu' : (u : ZMod 2) = 1 := zmod2_of_odd hu
        have hv' : (v : ZMod 2) = 1 := zmod2_of_odd hv
        have h1odd : (17 - 2 * (u % 8)) % 2 = 1 := by omega
        have hodd : ((v * (17 - 2 * (u % 8))) % 8) % 2 = 1 := by
          rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), Nat.mul_mod, hv, h1odd]
        have hrhs : (((v * (17 - 2 * (u % 8))) % 8 : ℕ) : ZMod 2) = 1 := zmod2_of_odd hodd
        rw [hu', hv', hrhs]; decide
      · have hcast : ∀ n : ℕ, ((n % 8 : ℕ) : ZMod 4) = (n : ZMod 4) := fun n => by
          conv_rhs => rw [← Nat.mod_add_div n 8]
          push_cast; rw [show (8 : ZMod 4) = 0 from rfl, zero_mul, add_zero]
        have heq : (v : ZMod 4) * (1 - 2 * (u : ZMod 4)) =
            (((v * (17 - 2 * (u % 8))) % 8 : ℕ) : ZMod 4) := by
          rw [hcast, Nat.cast_mul]
          have h9 : (17 - 2 * (u % 8) : ℕ) + 2 * (u % 8) = 17 := by omega
          have hsub4 := congrArg (fun n : ℕ => (n : ZMod 4)) h9
          push_cast at hsub4
          rw [hcast] at hsub4
          have h91 : (17 : ZMod 4) = 1 := rfl
          rw [h91] at hsub4
          linear_combination -(v : ZMod 4) * hsub4
        rw [heq]

/-- Move C in mod-8 form (`d = 0, 2`: `(u+4, v+4)`; `d = 1`: `(u + 2v, v + 2u)`). -/
lemma move_C_mod8 {k : ℕ} (hk : 1 ≤ k) {s d : ℕ} (hsd : s + d ≤ k)
    {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    ((d = 0 ∨ d = 2) →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * ((u + 4 : ℕ) : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * ((v + 4 : ℕ) : ZMod (2 ^ k)))) ∧
    (d = 1 →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * ((u + 2 * v : ℕ) : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * ((v + 2 * u : ℕ) : ZMod (2 ^ k)))) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hu_u : IsUnit (u : ZMod (2 ^ k)) := isUnit_of_odd_nat hk hu
  have hv_u : IsUnit (v : ZMod (2 ^ k)) := isUnit_of_odd_nat hk hv
  have hmod_le : ∀ m : ℕ, 2 ^ min 3 (k - m) ∣ 8 := fun m => Nat.pow_dvd_pow 2 (min_le_left _ _)
  have hcongr : ∀ (w1 w1' w2 w2' : ZMod (2 ^ k)), IsUnit w1 → IsUnit w2 →
      w1.val % 8 = w1'.val % 8 → w2.val % 8 = w2'.val % 8 →
      Isometric ((2 : ZMod (2 ^ k)) ^ s * w1) ((2 : ZMod (2 ^ k)) ^ (s + d) * w2)
        ((2 : ZMod (2 ^ k)) ^ s * w1') ((2 : ZMod (2 ^ k)) ^ (s + d) * w2') :=
    fun w1 w1' w2 w2' hw1 hw2 h1 h2 =>
      isometric_of_mod_prec hk (by omega) hsd hw1 hw2
        (by rw [← Nat.mod_mod_of_dvd w1.val (hmod_le s), ← Nat.mod_mod_of_dvd w1'.val (hmod_le s), h1])
        (by rw [← Nat.mod_mod_of_dvd w2.val (hmod_le (s + d)),
          ← Nat.mod_mod_of_dvd w2'.val (hmod_le (s + d)), h2])
  have hmod8_eq : ∀ (x y : ZMod (2 ^ k)),
      (∀ (hk3 : 3 ≤ k),
        ZMod.castHom (by simpa using Nat.pow_dvd_pow 2 hk3 : 8 ∣ 2 ^ k) (ZMod 8) x =
        ZMod.castHom (by simpa using Nat.pow_dvd_pow 2 hk3 : 8 ∣ 2 ^ k) (ZMod 8) y) →
      (k < 3 → x = y) → x.val % 8 = y.val % 8 := by
    intro x y hge hlt
    by_cases hk3 : 3 ≤ k
    · have h8dvd : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk3
      have hf : ∀ z : ZMod (2 ^ k), z.val % 8 = (ZMod.castHom h8dvd (ZMod 8) z).val := fun z => by
        conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast]
      rw [hf, hf, hge hk3]
    · rw [hlt (by omega)]
  have hodd8 : ∀ n : ℕ, n % 2 = 1 → (n : ZMod 8) = 1 ∨ (n : ZMod 8) = 3 ∨ (n : ZMod 8) = 5 ∨ (n : ZMod 8) = 7 :=
    fun _ hn => zmod8_odd_cases hn
  constructor
  · intro hd02
    rcases hd02 with rfl | rfl
    · have hw : IsUnit ((u : ZMod (2 ^ k)) * 1 ^ 2 + (2 : ZMod (2 ^ k)) ^ 0 * (v : ZMod (2 ^ k)) * 2 ^ 2) := by
        rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
        unfold modPHom
        simp only [one_pow, mul_one, pow_zero, one_mul, map_add, map_mul, map_pow, map_natCast, map_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by decide), mul_zero, add_zero]
        rw [zmod2_of_odd hu]; exact one_ne_zero
      refine (binary_move_C hk (x := 1) (y := 2) hu_u hv_u hw).trans
        (hcongr _ _ _ _ hw ((hu_u.mul hv_u).mul hw) ?_ ?_)
      · apply hmod8_eq
        · intro hk3
          simp only [map_add, map_mul, map_pow, map_one, map_natCast, map_ofNat, Nat.cast_add]
          rcases hodd8 u hu with h1 | h1 | h1 | h1 <;> rcases hodd8 v hv with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> decide
        · intro hlt
          have h4 : (4 : ZMod (2 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr (by
            have h12 : k = 1 ∨ k = 2 := by omega
            rcases h12 with rfl | rfl <;> decide)
          push_cast; linear_combination ((v : ZMod (2 ^ k)) - 1) * h4
      · apply hmod8_eq
        · intro hk3
          simp only [map_add, map_mul, map_pow, map_one, map_natCast, map_ofNat, Nat.cast_add]
          rcases hodd8 u hu with h1 | h1 | h1 | h1 <;> rcases hodd8 v hv with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> decide
        · intro hlt
          have h4 : (4 : ZMod (2 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr (by
            have h12 : k = 1 ∨ k = 2 := by omega
            rcases h12 with rfl | rfl <;> decide)
          have hu2 : (u : ZMod (2 ^ k)) ^ 2 = 1 := by
            have : k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl
            · rw [zmod2_of_odd hu]; decide
            · exact zmod4_sq_of_odd hu
          push_cast
          linear_combination ((v : ZMod (2 ^ k))) * hu2 +
            ((u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) ^ 2 - 1) * h4
    · have hw : IsUnit ((u : ZMod (2 ^ k)) * 1 ^ 2 + (2 : ZMod (2 ^ k)) ^ 2 * (v : ZMod (2 ^ k)) * 1 ^ 2) := by
        rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
        unfold modPHom
        simp only [one_pow, mul_one, map_add, map_mul, map_pow, map_natCast, map_ofNat]
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by decide), zero_mul, add_zero]
        rw [zmod2_of_odd hu]; exact one_ne_zero
      refine (binary_move_C hk (x := 1) (y := 1) hu_u hv_u hw).trans
        (hcongr _ _ _ _ hw ((hu_u.mul hv_u).mul hw) ?_ ?_)
      · apply hmod8_eq
        · intro hk3
          simp only [map_add, map_mul, map_pow, map_one, map_natCast, map_ofNat, Nat.cast_add]
          rcases hodd8 u hu with h1 | h1 | h1 | h1 <;> rcases hodd8 v hv with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> decide
        · intro hlt
          have h4 : (4 : ZMod (2 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr (by
            have h12 : k = 1 ∨ k = 2 := by omega
            rcases h12 with rfl | rfl <;> decide)
          push_cast; linear_combination ((v : ZMod (2 ^ k)) - 1) * h4
      · apply hmod8_eq
        · intro hk3
          simp only [map_add, map_mul, map_pow, map_one, map_natCast, map_ofNat, Nat.cast_add]
          rcases hodd8 u hu with h1 | h1 | h1 | h1 <;> rcases hodd8 v hv with h2 | h2 | h2 | h2 <;>
            rw [h1, h2] <;> decide
        · intro hlt
          have h4 : (4 : ZMod (2 ^ k)) = 0 := (ZMod.natCast_eq_zero_iff 4 (2 ^ k)).mpr (by
            have h12 : k = 1 ∨ k = 2 := by omega
            rcases h12 with rfl | rfl <;> decide)
          have hu2 : (u : ZMod (2 ^ k)) ^ 2 = 1 := by
            have : k = 1 ∨ k = 2 := by omega
            rcases this with rfl | rfl
            · rw [zmod2_of_odd hu]; decide
            · exact zmod4_sq_of_odd hu
          push_cast
          linear_combination ((v : ZMod (2 ^ k))) * hu2 +
            ((u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) ^ 2 - 1) * h4
  · rintro rfl
    have hw : IsUnit ((u : ZMod (2 ^ k)) * 1 ^ 2 + (2 : ZMod (2 ^ k)) ^ 1 * (v : ZMod (2 ^ k)) * 1 ^ 2) := by
      rw [isUnit_zmod_prime_pow_iff Nat.prime_two hk]
      unfold modPHom
      simp only [one_pow, mul_one, pow_one, map_add, map_mul, map_natCast, map_ofNat]
      have h20 : (2 : ZMod 2) = 0 := rfl
      rw [h20, zero_mul, add_zero]
      rw [zmod2_of_odd hu]; exact one_ne_zero
    refine (binary_move_C hk (x := 1) (y := 1) hu_u hv_u hw).trans
      (hcongr _ _ _ _ hw ((hu_u.mul hv_u).mul hw) ?_ ?_)
    · have heq : (u : ZMod (2 ^ k)) * 1 ^ 2 + (2 : ZMod (2 ^ k)) ^ 1 * (v : ZMod (2 ^ k)) * 1 ^ 2 =
          ((u + 2 * v : ℕ) : ZMod (2 ^ k)) := by push_cast; ring
      rw [heq]
    · apply hmod8_eq
      · intro hk3
        simp only [map_add, map_mul, map_pow, map_one, map_natCast, map_ofNat, Nat.cast_add, Nat.cast_mul]
        rcases hodd8 u hu with h1 | h1 | h1 | h1 <;> rcases hodd8 v hv with h2 | h2 | h2 | h2 <;>
          rw [h1, h2] <;> decide
      · intro hlt
        have hu2 : (u : ZMod (2 ^ k)) ^ 2 = 1 := by
          have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl
          · rw [zmod2_of_odd hu]; decide
          · exact zmod4_sq_of_odd hu
        have hv2 : (v : ZMod (2 ^ k)) ^ 2 = 1 := by
          have : k = 1 ∨ k = 2 := by omega
          rcases this with rfl | rfl
          · rw [zmod2_of_odd hv]; decide
          · exact zmod4_sq_of_odd hv
        push_cast
        linear_combination (v : ZMod (2 ^ k)) * hu2 + (2 * (u : ZMod (2 ^ k))) * hv2

/-! ### Lifting of solutions (`Lemma 12`) -/

/-- **Lemma 12 (`lem:levsol`)**: If `k ≥ 3`, `s ≤ r ≤ k - 3` (`t = k - r ≥ 3`), and two pairs in
`F_{k+1}(s, r)` are isometric modulo `2 ^ k`, then they are isometric modulo `2 ^ (k + 1)`.
Used to lift `(1, 2)` at `k = 5` to `k = 6` for our elementary Hilbert-symbol invariant! -/
theorem lift_isometric_two_pow {k s r : ℕ} (hk : 3 ≤ k) (hsr : s ≤ r) (hrt : r + 3 ≤ k)
    {u v u' v' : ℕ} (_hu : u % 2 = 1) (_hv : v % 2 = 1) (hu' : u' % 2 = 1) (hv' : v' % 2 = 1)
    (hiso_k : Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * (u' : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ r * (v' : ZMod (2 ^ k)))) :
    Isometric ((2 : ZMod (2 ^ (k + 1))) ^ s * (u : ZMod (2 ^ (k + 1))))
        ((2 : ZMod (2 ^ (k + 1))) ^ r * (v : ZMod (2 ^ (k + 1))))
        ((2 : ZMod (2 ^ (k + 1))) ^ s * (u' : ZMod (2 ^ (k + 1))))
        ((2 : ZMod (2 ^ (k + 1))) ^ r * (v' : ZMod (2 ^ (k + 1)))) := by
  -- Use `lem_red_prime_pow` at level `k` and `k + 1`!
  rw [← isometry_criterion_prime_pow Nat.prime_two (by omega) (fun _ => by omega)] at hiso_k ⊢
  rw [lem_red_prime_pow Nat.prime_two (by omega) (fun _ => by omega)] at hiso_k ⊢
  obtain ⟨xk, yk, hxk, hyk, hxyk, hQsk⟩ := hiso_k
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  -- Lift `xk, yk` to integer vectors `x0, y0 : Fin 3 → ℤ`
  let x0 : Fin 3 → ℤ := fun i => ((xk i).val : ℤ)
  let y0 : Fin 3 → ℤ := fun i => ((yk i).val : ℤ)
  let d : ℕ := r - s
  let t : ℕ := k - r
  let K : ℕ := k + 1 - s
  have hK : 4 ≤ K := by omega
  have ht : 3 ≤ t := by omega
  let g : Fin 3 → ℤ := ![(u : ℤ), (2 : ℤ) ^ d * (v : ℤ), -((2 : ℤ) ^ r * (u : ℤ) * (v : ℤ))]
  let Q0 : (Fin 3 → ℤ) → ℤ := fun x => g 0 * x 0 ^ 2 + g 1 * x 1 ^ 2 + g 2 * x 2 ^ 2
  let B0 : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℤ := fun x y =>
    g 0 * x 0 * y 0 + g 1 * x 1 * y 1 + g 2 * x 2 * y 2
  have hQ_link : ∀ (m : ℕ) (x : Fin 3 → ℤ),
      QForm ((2 : ZMod (2 ^ m)) ^ s * (u : ZMod (2 ^ m)))
        ((2 : ZMod (2 ^ m)) ^ r * (v : ZMod (2 ^ m))) (fun i => (x i : ZMod (2 ^ m))) =
      (2 : ZMod (2 ^ m)) ^ s * (Q0 x : ZMod (2 ^ m)) := by
    intro m x
    simp only [QForm, Q0, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vecTail_cons, vecHead_cons]
    push_cast
    rw [show r = s + d by omega, pow_add]; ring
  have hB_link : ∀ (m : ℕ) (x y : Fin 3 → ℤ),
      2 * BForm ((2 : ZMod (2 ^ m)) ^ s * (u : ZMod (2 ^ m)))
        ((2 : ZMod (2 ^ m)) ^ r * (v : ZMod (2 ^ m)))
        (fun i => (x i : ZMod (2 ^ m))) (fun i => (y i : ZMod (2 ^ m))) =
      (2 : ZMod (2 ^ m)) ^ s * ((2 * B0 x y : ℤ) : ZMod (2 ^ m)) := by
    intro m x y
    simp only [BForm, B0, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vecTail_cons, vecHead_cons]
    push_cast
    rw [show r = s + d by omega, pow_add]; ring
  have hdvd_of_zmod : ∀ (m : ℕ) (z : ℤ), (z : ZMod (2 ^ m)) = 0 ↔ ((2 : ℤ) ^ m) ∣ z := by
    intro m z
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z (2 ^ m))
  have hcancel_s : ∀ (m : ℕ) (hms : s ≤ m) (z : ℤ),
      (2 : ZMod (2 ^ m)) ^ s * (z : ZMod (2 ^ m)) = 0 ↔ ((2 : ℤ) ^ (m - s)) ∣ z := by
    intro m hms z
    have hcast : (2 : ZMod (2 ^ m)) ^ s * (z : ZMod (2 ^ m)) = (((2 : ℤ) ^ s * z : ℤ) : ZMod (2 ^ m)) := by
      push_cast; rfl
    rw [hcast, hdvd_of_zmod]
    have hpow : (2 : ℤ) ^ m = (2 : ℤ) ^ s * (2 : ℤ) ^ (m - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    rw [hpow, mul_dvd_mul_iff_left (pow_ne_zero s (by decide))]
  have hEx0 : (2 : ℤ) ^ (K - 1) ∣ (Q0 x0 - (u' : ℤ)) := by
    have h1 : (2 : ZMod (2 ^ k)) ^ s * ((Q0 x0 - (u' : ℤ) : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [Int.cast_sub, mul_sub, ← hQ_link k x0]
      have hx_eq : (fun i => (x0 i : ZMod (2 ^ k))) = xk := by
        ext i; simp [x0]
      rw [hx_eq, hxk]; push_cast; ring
    simpa [K, show k - s = K - 1 by omega] using (hcancel_s k (by omega) _).mp h1
  have hEy0 : (2 : ℤ) ^ (K - 1) ∣ (Q0 y0 - (2 : ℤ) ^ d * (v' : ℤ)) := by
    have h1 : (2 : ZMod (2 ^ k)) ^ s * ((Q0 y0 - (2 : ℤ) ^ d * (v' : ℤ) : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [Int.cast_sub, mul_sub, ← hQ_link k y0]
      have hy_eq : (fun i => (y0 i : ZMod (2 ^ k))) = yk := by
        ext i; simp [y0]
      rw [hy_eq, hyk]; push_cast
      rw [show r = s + d by omega, pow_add]; ring
    simpa [K, show k - s = K - 1 by omega] using (hcancel_s k (by omega) _).mp h1
  have hExy0 : (2 : ℤ) ^ (K - 1) ∣ (2 * B0 x0 y0) := by
    have h1 : (2 : ZMod (2 ^ k)) ^ s * ((2 * B0 x0 y0 : ℤ) : ZMod (2 ^ k)) = 0 := by
      rw [← hB_link k x0 y0]
      have hx_eq : (fun i => (x0 i : ZMod (2 ^ k))) = xk := by
        ext i; simp [x0]
      have hy_eq : (fun i => (y0 i : ZMod (2 ^ k))) = yk := by
        ext i; simp [y0]
      rw [hx_eq, hy_eq, hxyk]
    simpa [K, show k - s = K - 1 by omega] using (hcancel_s k (by omega) _).mp h1
  -- Step 0: Q0 x0 is odd, so some index i has g i * x0 i odd
  have hQx0_odd : Q0 x0 % 2 = 1 := by
    rcases hEx0 with ⟨q, hq⟩
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (K - 1) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨m, hm⟩
    rw [hm, mul_assoc] at hq
    omega
  have hex_i : ∃ i : Fin 3, (g i * x0 i) % 2 = 1 := by
    by_contra hall
    push Not at hall
    have hsq_even : ∀ a b : ℤ, (a * b) % 2 ≠ 1 → (a * b ^ 2) % 2 = 0 := fun a b hab => by
      have h0 : (a * b) % 2 = 0 := by omega
      rw [sq, ← mul_assoc, Int.mul_emod, h0, zero_mul, Int.zero_emod]
    have h0 := hsq_even (g 0) (x0 0) (hall 0)
    have h1 := hsq_even (g 1) (x0 1) (hall 1)
    have h2 := hsq_even (g 2) (x0 2) (hall 2)
    dsimp only [Q0] at hQx0_odd
    omega
  obtain ⟨i0, hi0_odd⟩ := hex_i
  -- Step 1: replace x0 by x1 = (1 + 2^(K-2) * ε) * x0 so 2^K ∣ Q0 x1 - u'
  rcases hEx0 with ⟨q1, hq1⟩
  let ε : ℤ := q1 % 2
  let lam : ℤ := 1 + (2 : ℤ) ^ (K - 2) * ε
  let x1 : Fin 3 → ℤ := fun i => lam * x0 i
  have hEx1 : (2 : ℤ) ^ K ∣ (Q0 x1 - (u' : ℤ)) := by
    have hQx1 : Q0 x1 = lam ^ 2 * Q0 x0 := by simp only [Q0, x1]; ring
    rw [hQx1]
    have hlam2 : lam ^ 2 = 1 + (2 : ℤ) ^ (K - 1) * ε + (2 : ℤ) ^ (2 * K - 4) * ε ^ 2 := by
      dsimp only [lam]
      have h1 : 2 * (2 : ℤ) ^ (K - 2) = (2 : ℤ) ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 : ((2 : ℤ) ^ (K - 2)) ^ 2 = (2 : ℤ) ^ (2 * K - 4) := by rw [← pow_mul]; congr 1; omega
      linear_combination ε * h1 + ε ^ 2 * h2
    rw [hlam2]
    have hdiff : (1 + (2 : ℤ) ^ (K - 1) * ε + (2 : ℤ) ^ (2 * K - 4) * ε ^ 2) * Q0 x0 - (u' : ℤ) =
        (2 : ℤ) ^ (K - 1) * (q1 + ε * Q0 x0) + (2 : ℤ) ^ (2 * K - 4) * (ε ^ 2 * Q0 x0) := by
      linear_combination hq1
    rw [hdiff]
    have hev : (2 : ℤ) ∣ (q1 + ε * Q0 x0) := by
      have : ε = 0 ∨ ε = 1 := by dsimp only [ε]; omega
      rcases this with h | h <;> (rw [h]; omega)
    rcases hev with ⟨m1, hm1⟩
    have hd1 : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ (K - 1) * (q1 + ε * Q0 x0) := by
      refine ⟨m1, ?_⟩
      rw [hm1, ← mul_assoc, mul_comm ((2 : ℤ) ^ (K - 1)) 2, ← pow_succ', show K - 1 + 1 = K by omega]
    have hd2 : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ (2 * K - 4) * (ε ^ 2 * Q0 x0) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
    exact dvd_add hd1 hd2
  have hExy1 : (2 : ℤ) ^ (K - 1) ∣ (2 * B0 x1 y0) := by
    have hB : 2 * B0 x1 y0 = lam * (2 * B0 x0 y0) := by simp only [B0, x1]; ring
    rw [hB]; exact dvd_mul_of_dvd_right hExy0 lam
  have hi0_odd1 : (g i0 * x1 i0) % 2 = 1 := by
    have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ (K - 2) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨m, hm⟩
    have : g i0 * x1 i0 = g i0 * x0 i0 + 2 * (m * ε * (g i0 * x0 i0)) := by
      dsimp only [x1, lam]; linear_combination (ε * g i0 * x0 i0) * hm
    omega
  -- Step 2: replace y0 by y1 = y0 + 2^(K-2) * η * e_{i0} so 2^K ∣ 2 * B0 x1 y1
  rcases hExy1 with ⟨q2, hq2⟩
  let η : ℤ := q2 % 2
  let y1 : Fin 3 → ℤ := fun i => y0 i + if i = i0 then (2 : ℤ) ^ (K - 2) * η else 0
  have hExy2 : (2 : ℤ) ^ K ∣ (2 * B0 x1 y1) := by
    have hB : 2 * B0 x1 y1 = 2 * B0 x1 y0 + (2 : ℤ) ^ (K - 1) * (η * (g i0 * x1 i0)) := by
      have h1 : 2 * (2 : ℤ) ^ (K - 2) = (2 : ℤ) ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have hi : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by fin_cases i0 <;> simp
      rcases hi with rfl | rfl | rfl
      · simp only [B0, y1, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero]
        linear_combination (η * g 0 * x1 0) * h1
      · simp only [B0, y1, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
        linear_combination (η * g 1 * x1 1) * h1
      · simp only [B0, y1, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero]
        linear_combination (η * g 2 * x1 2) * h1
    rw [hB, hq2]
    have hev : (2 : ℤ) ∣ (q2 + η * (g i0 * x1 i0)) := by
      have : η = 0 ∨ η = 1 := by dsimp only [η]; omega
      rcases this with h | h <;> (rw [h]; omega)
    rcases hev with ⟨m2, hm2⟩
    refine ⟨m2, ?_⟩
    have hpow : (2 : ℤ) ^ K = (2 : ℤ) ^ (K - 1) * 2 := by rw [← pow_succ, show K - 1 + 1 = K by omega]
    linear_combination (2 : ℤ) ^ (K - 1) * hm2 - m2 * hpow
  have hEy1 : (2 : ℤ) ^ (K - 1) ∣ (Q0 y1 - (2 : ℤ) ^ d * (v' : ℤ)) := by
    have hQ : Q0 y1 - (2 : ℤ) ^ d * (v' : ℤ) =
        (Q0 y0 - (2 : ℤ) ^ d * (v' : ℤ)) + (2 : ℤ) ^ (K - 1) * (η * g i0 * y0 i0) +
        (2 : ℤ) ^ (2 * K - 4) * (η ^ 2 * g i0) := by
      have h1 : 2 * (2 : ℤ) ^ (K - 2) = (2 : ℤ) ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 : ((2 : ℤ) ^ (K - 2)) ^ 2 = (2 : ℤ) ^ (2 * K - 4) := by rw [← pow_mul]; congr 1; omega
      have hi : i0 = 0 ∨ i0 = 1 ∨ i0 = 2 := by fin_cases i0 <;> simp
      rcases hi with rfl | rfl | rfl
      · simp only [Q0, y1, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, add_zero]
        linear_combination (η * g 0 * y0 0) * h1 + (η ^ 2 * g 0) * h2
      · simp only [Q0, y1, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, add_zero]
        linear_combination (η * g 1 * y0 1) * h1 + (η ^ 2 * g 1) * h2
      · simp only [Q0, y1, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, add_zero]
        linear_combination (η * g 2 * y0 2) * h1 + (η ^ 2 * g 2) * h2
    rw [hQ]
    exact dvd_add (dvd_add hEy0 (dvd_mul_right _ _)) (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  -- Step 3: replace y1 by y2 = (1 + 2^(t-1) * w) * y1 so 2^K ∣ Q0 y2 - 2^d v'
  rcases hEy1 with ⟨q3, hq3⟩
  let w : ℤ := q3 % 2
  let mu : ℤ := 1 + (2 : ℤ) ^ (t - 1) * w
  let y2 : Fin 3 → ℤ := fun i => mu * y1 i
  have hEy2 : (2 : ℤ) ^ K ∣ (Q0 y2 - (2 : ℤ) ^ d * (v' : ℤ)) := by
    have hQ : Q0 y2 = mu ^ 2 * Q0 y1 := by simp only [Q0, y2]; ring
    rw [hQ]
    have hmu2 : mu ^ 2 = 1 + (2 : ℤ) ^ t * w + (2 : ℤ) ^ (2 * t - 2) * w ^ 2 := by
      dsimp only [mu]
      have h1 : 2 * (2 : ℤ) ^ (t - 1) = (2 : ℤ) ^ t := by rw [← pow_succ']; congr 1; omega
      have h2 : ((2 : ℤ) ^ (t - 1)) ^ 2 = (2 : ℤ) ^ (2 * t - 2) := by rw [← pow_mul]; congr 1; omega
      linear_combination w * h1 + w ^ 2 * h2
    rw [hmu2]
    have hQy1 : Q0 y1 = (2 : ℤ) ^ d * (v' : ℤ) + (2 : ℤ) ^ (K - 1) * q3 := by linarith
    have hKdt : K - 1 = d + t := by omega
    have hdt : (2 : ℤ) ^ t * (2 : ℤ) ^ d = (2 : ℤ) ^ (K - 1) := by
      rw [← pow_add, show t + d = K - 1 by omega]
    have hdiff : (1 + (2 : ℤ) ^ t * w + (2 : ℤ) ^ (2 * t - 2) * w ^ 2) * Q0 y1 - (2 : ℤ) ^ d * (v' : ℤ) =
        (2 : ℤ) ^ (K - 1) * (q3 + w * (v' : ℤ)) +
        (2 : ℤ) ^ (2 * t - 2 + d) * (w ^ 2 * (v' : ℤ)) +
        (2 : ℤ) ^ (K - 1 + t) * (w * q3) +
        (2 : ℤ) ^ (K - 1 + (2 * t - 2)) * (w ^ 2 * q3) := by
      rw [hQy1]
      have hp1 : (2 : ℤ) ^ (2 * t - 2) * (2 : ℤ) ^ d = (2 : ℤ) ^ (2 * t - 2 + d) := (pow_add _ _ _).symm
      have hp2 : (2 : ℤ) ^ t * (2 : ℤ) ^ (K - 1) = (2 : ℤ) ^ (K - 1 + t) := by rw [mul_comm, ← pow_add]
      have hp3 : (2 : ℤ) ^ (2 * t - 2) * (2 : ℤ) ^ (K - 1) = (2 : ℤ) ^ (K - 1 + (2 * t - 2)) := by
        rw [mul_comm, ← pow_add]
      linear_combination (w * (v' : ℤ)) * hdt + (w ^ 2 * (v' : ℤ)) * hp1 +
        (w * q3) * hp2 + (w ^ 2 * q3) * hp3
    rw [hdiff]
    have hev : (2 : ℤ) ∣ (q3 + w * (v' : ℤ)) := by
      have : w = 0 ∨ w = 1 := by dsimp only [w]; omega
      rcases this with h | h <;> (rw [h]; omega)
    rcases hev with ⟨m3, hm3⟩
    have hd1 : (2 : ℤ) ^ K ∣ (2 : ℤ) ^ (K - 1) * (q3 + w * (v' : ℤ)) := by
      refine ⟨m3, ?_⟩
      rw [hm3, ← mul_assoc, mul_comm ((2 : ℤ) ^ (K - 1)) 2, ← pow_succ', show K - 1 + 1 = K by omega]
    exact dvd_add (dvd_add (dvd_add hd1
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _))
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _))
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _)
  have hExy3 : (2 : ℤ) ^ K ∣ (2 * B0 x1 y2) := by
    have hB : 2 * B0 x1 y2 = mu * (2 * B0 x1 y1) := by simp only [B0, y2]; ring
    rw [hB]; exact dvd_mul_of_dvd_right hExy2 mu
  -- Project `x1, y2` into `ZMod (2 ^ (k + 1))`!
  let x' : Fin 3 → ZMod (2 ^ (k + 1)) := fun i => (x1 i : ZMod (2 ^ (k + 1)))
  let y' : Fin 3 → ZMod (2 ^ (k + 1)) := fun i => (y2 i : ZMod (2 ^ (k + 1)))
  refine ⟨x', y', ?_, ?_, ?_, ?_⟩
  · have h0 : (2 : ZMod (2 ^ (k + 1))) ^ s * ((Q0 x1 - (u' : ℤ) : ℤ) : ZMod (2 ^ (k + 1))) = 0 :=
      (hcancel_s (k + 1) (by omega) _).mpr (by simpa [K] using hEx1)
    rw [hQ_link (k + 1) x1]
    rw [Int.cast_sub, mul_sub] at h0
    have h1 := sub_eq_zero.mp h0
    simpa [Int.cast_natCast] using h1
  · have h0 : (2 : ZMod (2 ^ (k + 1))) ^ s * ((Q0 y2 - (2 : ℤ) ^ d * (v' : ℤ) : ℤ) : ZMod (2 ^ (k + 1))) = 0 :=
      (hcancel_s (k + 1) (by omega) _).mpr (by simpa [K] using hEy2)
    rw [hQ_link (k + 1) y2]
    rw [Int.cast_sub, mul_sub] at h0
    have h1 : (2 : ZMod (2 ^ (k + 1))) ^ s * (Q0 y2 : ZMod (2 ^ (k + 1))) =
        (2 : ZMod (2 ^ (k + 1))) ^ s * ((2 : ZMod (2 ^ (k + 1))) ^ d * (v' : ZMod (2 ^ (k + 1)))) := by
      simpa [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using sub_eq_zero.mp h0
    rw [h1, show r = s + d by omega, pow_add (2 : ZMod (2 ^ (k + 1))) s d]; ring
  · rw [hB_link (k + 1) x1 y2]
    exact (hcancel_s (k + 1) (by omega) _).mpr (by simpa [K] using hExy3)
  · -- `x' ≡ x0 (mod 2)` and `y' ≡ y0 (mod 2)`, so `QStar(x' × y') ≡ QStar(xk × yk) (mod 2)` is odd!
    rw [isUnit_zmod_prime_pow_iff Nat.prime_two (by omega)]
    have hx_mod2 : ∀ i : Fin 3, modPHom 2 (k + 1) (by omega) (x' i) = modPHom 2 k (by omega) (xk i) := by
      intro i
      have hlam2 : (lam : ZMod 2) = 1 := by
        dsimp only [lam]; push_cast
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by omega), zero_mul, add_zero]
      rw [show x' i = ((x1 i : ℤ) : ZMod (2 ^ (k + 1))) from rfl, map_intCast]
      simp only [x1, x0, Int.cast_mul, Int.cast_natCast, hlam2, one_mul]
      unfold modPHom
      conv_rhs => rw [← ZMod.natCast_zmod_val (xk i), map_natCast]
    have hy_mod2 : ∀ i : Fin 3, modPHom 2 (k + 1) (by omega) (y' i) = modPHom 2 k (by omega) (yk i) := by
      intro i
      have hmu2 : (mu : ZMod 2) = 1 := by
        dsimp only [mu]; push_cast
        have h20 : (2 : ZMod 2) = 0 := rfl
        rw [h20, zero_pow (by omega), zero_mul, add_zero]
      rw [show y' i = ((y2 i : ℤ) : ZMod (2 ^ (k + 1))) from rfl, map_intCast]
      simp only [y2, y1, y0, Int.cast_mul, Int.cast_add, hmu2, one_mul]
      have hite : ((if i = i0 then (2 : ℤ) ^ (K - 2) * η else 0 : ℤ) : ZMod 2) = 0 := by
        split_ifs
        · rw [Int.cast_mul, Int.cast_pow, show ((2 : ℤ) : ZMod 2) = 0 from rfl,
            zero_pow (by omega), zero_mul]
        · simp
      rw [hite, add_zero, Int.cast_natCast]
      unfold modPHom
      conv_rhs => rw [← ZMod.natCast_zmod_val (yk i), map_natCast]
    have hmap : modPHom 2 (k + 1) (by omega)
        (QStar ((2 : ZMod (2 ^ (k + 1))) ^ s * (u : ZMod (2 ^ (k + 1))))
          ((2 : ZMod (2 ^ (k + 1))) ^ r * (v : ZMod (2 ^ (k + 1)))) (cross3 x' y')) =
        modPHom 2 k (by omega)
        (QStar ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
          ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k))) (cross3 xk yk)) := by
      simp only [QStar, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        vecTail_cons, vecHead_cons, map_add, map_sub, map_mul, map_pow, map_neg,
        hx_mod2, hy_mod2]
      simp only [modPHom, map_natCast, map_ofNat]
    rw [hmap]
    exact (isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) _).mp hQsk

/-! ### Elementary Invariants (`Lemma 14`: `I₁`, `I₂`, `I_+`, and `IsIso`) -/

/-- Invariant `I₁`: set of odd residues `w ∈ ZMod (2 ^ min 3 (k - s))` such that `Q(x) = 2^s * w'`
for some `x` and `w' ≡ w`. Stated cleanly via `valP 2 k (Q(x)) = s` and `(Q(x).val / 2^s) % 2^p`. -/
def invI1 (k s : ℕ) (a b : ZMod (2 ^ k)) : Finset ℕ :=
  (Finset.univ.filter fun x : Fin 3 → ZMod (2 ^ k) =>
    valP 2 k (QForm a b x) = s).image fun x =>
    ((QForm a b x).val / 2 ^ s) % 2 ^ min 3 (k - s)

/-- Invariant `I₂` (for `r < k`, i.e., `t = k - r ≥ 1`): values of `(Q(x).val / 2^r) % 2^min 3 (k-r)`
for `x ∈ kernelSet2 k r a b` with `valP 2 k (QForm a b x) = r`. -/
def invI2 (k r : ℕ) (a b : ZMod (2 ^ k)) : Finset ℕ :=
  ((kernelSet2 k r a b).filter fun x : Fin 3 → ZMod (2 ^ k) =>
    valP 2 k (QForm a b x) = r).image fun x =>
    ((QForm a b x).val / 2 ^ r) % 2 ^ min 3 (k - r)

/-- Elementary primitive-isotropy invariant `IsIso`: existence of a primitive vector `x`
with `QForm a b x = 0` in `ZMod (2 ^ k)`. Replaces `ℚ_2` Hilbert symbol completely! -/
def isIso2 (k : ℕ) (hk : 1 ≤ k) (a b : ZMod (2 ^ k)) : Prop :=
  ∃ x : Fin 3 → ZMod (2 ^ k), (∃ i : Fin 3, modPHom 2 k hk (x i) ≠ 0) ∧ QForm a b x = 0

lemma invI1_preserved {k s : ℕ} {a b c d : ZMod (2 ^ k)} (hiso : Isometric a b c d) :
    invI1 k s a b = invI1 k s c d := by
  rcases hiso with ⟨M, hM, hQ⟩
  obtain ⟨Minv, hMM, _, _⟩ := matrix_inv_of_isUnit_det M hM
  ext val
  simp only [invI1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hv, rfl⟩
    refine ⟨Minv.mulVec x, ?_, ?_⟩
    · rw [← hQ (Minv.mulVec x), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]; exact hv
    · rw [← hQ (Minv.mulVec x), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  · rintro ⟨x, hv, rfl⟩
    exact ⟨M.mulVec x, by rw [hQ]; exact hv, by rw [hQ]⟩

lemma invI2_preserved {k r : ℕ} {a b c d : ZMod (2 ^ k)} (hiso : Isometric a b c d) :
    invI2 k r a b = invI2 k r c d := by
  rcases hiso with ⟨M, hM, hQ⟩
  obtain ⟨Minv, hMM, _, _⟩ := matrix_inv_of_isUnit_det M hM
  have h2B : ∀ x y, 2 * BForm a b (M.mulVec x) (M.mulVec y) = 2 * BForm c d x y := by
    intro x y; have h := hQ (x + y); rw [Matrix.mulVec_add, QForm_add, QForm_add, hQ, hQ] at h
    linear_combination h
  ext val
  simp only [invI2, kernelSet2, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨hker, hv⟩, rfl⟩
    refine ⟨Minv.mulVec x, ⟨fun y => ?_, ?_⟩, ?_⟩
    · rw [← h2B (Minv.mulVec x) y, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
      exact hker (M.mulVec y)
    · rw [← hQ (Minv.mulVec x), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]; exact hv
    · rw [← hQ (Minv.mulVec x), Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  · rintro ⟨x, ⟨hker, hv⟩, rfl⟩
    refine ⟨M.mulVec x, ⟨fun y => ?_, by rw [hQ]; exact hv⟩, by rw [hQ]⟩
    have hy : y = M.mulVec (Minv.mulVec y) := by rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [hy, h2B]; exact hker (Minv.mulVec y)

lemma isIso2_preserved {k : ℕ} (hk : 1 ≤ k) {a b c d : ZMod (2 ^ k)} (hiso : Isometric a b c d) :
    isIso2 k hk a b ↔ isIso2 k hk c d := by
  have hdir : ∀ {a0 b0 c0 d0 : ZMod (2 ^ k)}, Isometric a0 b0 c0 d0 →
      isIso2 k hk c0 d0 → isIso2 k hk a0 b0 := by
    rintro a0 b0 c0 d0 ⟨M, hM, hQ⟩ ⟨x, ⟨i, hi⟩, hQx⟩
    obtain ⟨Minv, _, hMinvM, _⟩ := matrix_inv_of_isUnit_det M hM
    refine ⟨M.mulVec x, ?_, by rw [hQ]; exact hQx⟩
    by_contra hall
    push Not at hall
    have h0 : modPHom 2 k hk (x i) = 0 := by
      set y := M.mulVec x
      have hx : x i = (Minv.mulVec y) i := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec, hMinvM, Matrix.one_mulVec]
      rw [hx]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul, hall, mul_zero,
        add_zero]
    exact hi h0
  exact ⟨hdir hiso.symm, hdir hiso⟩

/-- Invariant `I_+` for `s ≥ 3, d ∈ {0, 2}, t = k - (s + d) ≥ 3`:
for `Q_0 = Q / 2^s = ⟨u, 2^d v, 0⟩` modulo `2^(d + 3)`, `u + v (mod 8)` is preserved!
Proved directly: any isometry of `Q` over `ZMod (2^k)` induces an isometry of `⟨u, 2^d v, 0⟩`
over `ZMod (2^(d+3))`, whose unique value of valuation `≥ d + 1` on vectors primitive mod `Rad`
is `2^d (u + v) mod 2^(d+3)`! -/
lemma invIPlus_preserved {k s d : ℕ} (hs : 3 ≤ s) (hd : d = 0 ∨ d = 2) (ht : s + d + 3 ≤ k)
    {u v u' v' : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) (hu' : u' % 2 = 1) (hv' : v' % 2 = 1)
    (hiso : Isometric ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * (v : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ s * (u' : ZMod (2 ^ k)))
        ((2 : ZMod (2 ^ k)) ^ (s + d) * (v' : ZMod (2 ^ k)))) :
    (u + v) % 8 = (u' + v') % 8 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have : NeZero (2 ^ (d + 3)) := ⟨by positivity⟩
  rcases hiso with ⟨M, hMdet, hQ⟩
  -- Reduce `M` to `M0` over `ZMod (2 ^ (d + 3))` (possible since `d + 3 ≤ k`!)
  have hd3k : 2 ^ (d + 3) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
  let proj : ZMod (2 ^ k) →+* ZMod (2 ^ (d + 3)) := ZMod.castHom hd3k (ZMod (2 ^ (d + 3)))
  let M0 : Matrix (Fin 3) (Fin 3) (ZMod (2 ^ (d + 3))) := M.map proj
  have hM0det : IsUnit M0.det := by
    have : M0.det = proj M.det := (RingHom.map_det proj M).symm
    rw [this]; exact hMdet.map proj
  -- `Q0(M0 ξ) = Q0'(ξ)` in `ZMod (2 ^ (d + 3))` where `Q0(x) = u x_0^2 + 2^d v x_1^2`!
  have hQ0 : ∀ ξ : Fin 3 → ZMod (2 ^ (d + 3)),
      let y := M0.mulVec ξ
      (u : ZMod (2 ^ (d + 3))) * y 0 ^ 2 + (2 : ZMod (2 ^ (d + 3))) ^ d * (v : ZMod (2 ^ (d + 3))) * y 1 ^ 2 =
      (u' : ZMod (2 ^ (d + 3))) * ξ 0 ^ 2 + (2 : ZMod (2 ^ (d + 3))) ^ d * (v' : ZMod (2 ^ (d + 3))) * ξ 1 ^ 2 := by
    intro ξ
    let ξk : Fin 3 → ZMod (2 ^ k) := fun i => ((ξ i).val : ZMod (2 ^ k))
    have hξ_proj : ∀ i, proj (ξk i) = ξ i := fun i => by
      simp [ξk, proj]
    have hEqk := hQ ξk
    -- Lift to `ℤ` and cancel `2 ^ s`!
    let yk := M.mulVec ξk
    have hy_proj : ∀ i, proj (yk i) = M0.mulVec ξ i := fun i => by
      simp only [yk, M0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
        map_add, map_mul, hξ_proj]
    have hQdiff : (2 : ZMod (2 ^ k)) ^ s *
        (((u : ZMod (2 ^ k)) * yk 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * yk 1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ (s + d) * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * yk 2 ^ 2) -
         ((u' : ZMod (2 ^ k)) * ξk 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v' : ZMod (2 ^ k)) * ξk 1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ (s + d) * (u' : ZMod (2 ^ k)) * (v' : ZMod (2 ^ k)) * ξk 2 ^ 2)) = 0 := by
      simp only [QForm, pow_add] at hEqk
      linear_combination hEqk
    -- Since `s + (d + 3) ≤ k`, `2 ^ s * z = 0` in `ZMod (2^k)` implies `2^(d+3) ∣ z.val`, i.e., `proj z = 0`!
    have hkill_proj : ∀ z : ZMod (2 ^ k), (2 : ZMod (2 ^ k)) ^ s * z = 0 → proj z = 0 := by
      intro z hz
      have hz' : ((2 : ℕ) : ZMod (2 ^ k)) ^ (k - (d + 3)) * z = 0 := by
        rw [Nat.cast_ofNat]
        have hpow : (2 : ZMod (2 ^ k)) ^ (k - (d + 3)) =
            (2 : ZMod (2 ^ k)) ^ (k - (d + 3) - s) * (2 : ZMod (2 ^ k)) ^ s := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, mul_assoc, hz, mul_zero]
      have hval := (pow_mul_eq_zero_iff Nat.prime_two (by omega) (d + 3) (by omega) z).mp hz'
      have hdvd := (pow_dvd_val_iff_le_valP Nat.prime_two (by omega) (d + 3) (by omega) z).mpr hval
      unfold proj
      rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd
    have hproj0 := hkill_proj _ hQdiff
    -- And `proj (2 ^ (s + d)) = 0` because `d + 3 ≤ s + d`!
    have hsd0 : proj ((2 : ZMod (2 ^ k)) ^ (s + d)) = 0 := by
      have h1 : proj ((2 : ZMod (2 ^ k)) ^ (s + d)) = ((2 ^ (s + d) : ℕ) : ZMod (2 ^ (d + 3))) := by
        rw [map_pow, map_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      rw [h1, ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow 2 (by omega)
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast, hsd0, zero_mul, sub_zero,
      hy_proj, hξ_proj] at hproj0
    have h2proj : proj 2 = 2 := map_ofNat proj 2
    rw [h2proj] at hproj0
    exact sub_eq_zero.mp hproj0
  -- Now evaluate `hQ0` at `ξ = ![1, 1, 0]` (if `d = 0`) or `ξ = ![2, 1, 0]` (if `d = 2`)!
  -- Because `M0` is invertible mod 2, for `ξ` primitive in coords `(0, 1)`, `y = M0.mulVec ξ`
  -- CANNOT have `y 0` and `y 1` both even unless `y 2` is odd — wait: `M0` preserves `Rad(Q0) = ⟨e_2⟩`!
  -- Indeed `2 * B0(M0 x, M0 z) = 2 * B0'(x, z)`, so `M0 e_2` has `y 0, y 1` both even!
  -- Since `M0` is invertible mod 2 and `M0 e_2 ≡ e_2 (mod 2)`, `M0` maps `(x_0, x_1) ≢ (0, 0) (mod 2)`
  -- to `(y_0, y_1) ≢ (0, 0) (mod 2)`!!
  have h2B0 : ∀ x z : Fin 3 → ZMod (2 ^ (d + 3)),
      let yx := M0.mulVec x; let yz := M0.mulVec z
      2 * ((u : ZMod (2 ^ (d + 3))) * yx 0 * yz 0 +
        (2 : ZMod (2 ^ (d + 3))) ^ d * (v : ZMod (2 ^ (d + 3))) * yx 1 * yz 1) =
      2 * ((u' : ZMod (2 ^ (d + 3))) * x 0 * z 0 +
        (2 : ZMod (2 ^ (d + 3))) ^ d * (v' : ZMod (2 ^ (d + 3))) * x 1 * z 1) := by
    intro x z
    have hadd := hQ0 (x + z)
    have hx := hQ0 x
    have hz := hQ0 z
    rw [Matrix.mulVec_add] at hadd
    simp only [Pi.add_apply] at hadd
    linear_combination hadd - hx - hz
  -- Show `M0 0 2` and `M0 1 2` are both even (from `h2B0 ![0, 0, 1] z`!)
  let f2 : ZMod (2 ^ (d + 3)) →+* ZMod 2 := modPHom 2 (d + 3) (by omega)
  have hcol2 : f2 (M0 0 2) = 0 ∧ f2 (M0 1 2) = 0 := by
    -- Wait: `h2B0 ![0, 0, 1] z = 0` for all `z`, and `M0` is surjective, so `2 * u * M0 0 2 * w 0 + 2^(d+1) * v * M0 1 2 * w 1 = 0` for all `w`!
    obtain ⟨M0inv, hM0inv, _, _⟩ := matrix_inv_of_isUnit_det M0 hM0det
    have hMe2 : M0.mulVec ![0, 0, 1] = fun i => M0 i 2 := by
      ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hkill0 : 2 * (u : ZMod (2 ^ (d + 3))) * M0 0 2 = 0 := by
      have h := h2B0 ![0, 0, 1] (M0inv.mulVec ![1, 0, 0])
      rw [Matrix.mulVec_mulVec, hM0inv, Matrix.one_mulVec, hMe2] at h
      simpa [mul_assoc] using h
    have hkill1 : 2 * ((2 : ZMod (2 ^ (d + 3))) ^ d * (v : ZMod (2 ^ (d + 3))) * M0 1 2) = 0 := by
      have h := h2B0 ![0, 0, 1] (M0inv.mulVec ![0, 1, 0])
      rw [Matrix.mulVec_mulVec, hM0inv, Matrix.one_mulVec, hMe2] at h
      simpa [mul_assoc] using h
    have hu_unit : IsUnit (u : ZMod (2 ^ (d + 3))) := isUnit_of_odd_nat (by omega) hu
    have hv_unit : IsUnit (v : ZMod (2 ^ (d + 3))) := isUnit_of_odd_nat (by omega) hv
    constructor
    · have h1 : (2 : ZMod (2 ^ (d + 3))) * M0 0 2 = 0 := by
        apply hu_unit.mul_left_eq_zero.mp; linear_combination hkill0
      exact (two_mul_eq_zero_imp Nat.prime_two (by omega) (fun _ => by omega) h1).2
    · have h1 : ((2 : ℕ) : ZMod (2 ^ (d + 3))) ^ (d + 1) * M0 1 2 = 0 := by
        rw [Nat.cast_ofNat]
        apply hv_unit.mul_left_eq_zero.mp
        have hpow : (2 : ZMod (2 ^ (d + 3))) ^ (d + 1) = 2 * (2 : ZMod (2 ^ (d + 3))) ^ d := pow_succ' 2 d
        rw [hpow]; linear_combination hkill1
      have hval := (pow_mul_eq_zero_iff Nat.prime_two (by omega) 2 (by omega) (M0 1 2)).mp (by
        have heq : (d + 3) - 2 = d + 1 := by omega
        rwa [heq])
      have hdvd : 2 ∣ (M0 1 2).val :=
        dvd_trans (by decide : 2 ∣ 2 ^ 2) ((pow_dvd_val_iff_le_valP Nat.prime_two (by omega) 2 (by omega) _).mpr hval)
      unfold f2 modPHom
      rw [← ZMod.natCast_zmod_val (M0 1 2), map_natCast, ZMod.natCast_eq_zero_iff]
      exact hdvd
  -- Hence if `(f2 (ξ 0), f2 (ξ 1)) ≠ (0, 0)`, then `(f2 (M0.mulVec ξ 0), f2 (M0.mulVec ξ 1)) ≠ (0, 0)`!
  have hprim : ∀ ξ : Fin 3 → ZMod (2 ^ (d + 3)),
      (f2 (ξ 0) ≠ 0 ∨ f2 (ξ 1) ≠ 0) →
      (f2 (M0.mulVec ξ 0) ≠ 0 ∨ f2 (M0.mulVec ξ 1) ≠ 0) := by
    intro ξ hξ
    by_contra hboth
    push Not at hboth
    -- The upper-left 2×2 block of `M0.map f2` has nonzero det because column 2 is `[0, 0, f2 (M0 2 2)]`!
    have hdet2 : f2 M0.det = (f2 (M0 0 0) * f2 (M0 1 1) - f2 (M0 0 1) * f2 (M0 1 0)) * f2 (M0 2 2) := by
      rw [Matrix.det_fin_three]
      simp only [map_add, map_sub, map_mul, hcol2.1, hcol2.2]
      ring
    have hdet_ne : f2 M0.det ≠ 0 := (isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) _).mp hM0det
    have h22_ne : f2 (M0 0 0) * f2 (M0 1 1) - f2 (M0 0 1) * f2 (M0 1 0) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet2; exact hdet_ne hdet2
    have heq0 : f2 (M0 0 0) * f2 (ξ 0) + f2 (M0 0 1) * f2 (ξ 1) = 0 := by
      have := hboth.1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul, hcol2.1,
        zero_mul, add_zero] at this
      exact this
    have heq1 : f2 (M0 1 0) * f2 (ξ 0) + f2 (M0 1 1) * f2 (ξ 1) = 0 := by
      have := hboth.2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, map_add, map_mul, hcol2.2,
        zero_mul, add_zero] at this
      exact this
    have hξ0 : (f2 (M0 0 0) * f2 (M0 1 1) - f2 (M0 0 1) * f2 (M0 1 0)) * f2 (ξ 0) = 0 := by
      linear_combination f2 (M0 1 1) * heq0 - f2 (M0 0 1) * heq1
    have hξ1 : (f2 (M0 0 0) * f2 (M0 1 1) - f2 (M0 0 1) * f2 (M0 1 0)) * f2 (ξ 1) = 0 := by
      linear_combination f2 (M0 0 0) * heq1 - f2 (M0 1 0) * heq0
    rcases hξ with h | h
    · exact h ((mul_eq_zero.mp hξ0).resolve_left h22_ne)
    · exact h ((mul_eq_zero.mp hξ1).resolve_left h22_ne)
  -- Now finish both `d = 0` and `d = 2`!
  rcases hd with rfl | rfl
  · -- `d = 0`: evaluate `hQ0` at `ξ = ![1, 1, 0]` in `ZMod 8`!
    have heq := hQ0 ![1, 1, 0]
    have hpr := hprim ![1, 1, 0] (Or.inl (by simp [f2, modPHom]))
    set y := M0.mulVec ![1, 1, 0]
    simp only [pow_zero, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one] at heq
    -- `u' + v'` is even (both odd!), so `u y0^2 + v y1^2` is even ⇒ `y0, y1` have same parity ⇒ BOTH ODD!
    have hy01_odd : f2 (y 0) ≠ 0 ∧ f2 (y 1) ≠ 0 := by
      have hmod2 : f2 ((u : ZMod 8) * y 0 ^ 2 + (v : ZMod 8) * y 1 ^ 2) =
          f2 ((u' : ZMod 8) + (v' : ZMod 8)) := congrArg f2 heq
      have hodd2 : ∀ n : ℕ, n % 2 = 1 → f2 (n : ZMod 8) = 1 := fun n hn => by
        unfold f2 modPHom; rw [map_natCast]; exact zmod2_of_odd hn
      rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow,
        hodd2 u hu, hodd2 v hv, hodd2 u' hu', hodd2 v' hv', one_mul, one_mul] at hmod2
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11] at hmod2
      have hsq2 : ∀ z : ZMod 2, z ^ 2 = z := by decide
      rw [hsq2, hsq2] at hmod2
      have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases h01 (f2 (y 0)) with h0 | h0 <;> rcases h01 (f2 (y 1)) with h1 | h1
      · exfalso; exact hpr.elim (fun h => h h0) (fun h => h h1)
      · rw [h0, h1] at hmod2; simp at hmod2
      · rw [h0, h1] at hmod2; simp at hmod2
      · exact ⟨by rw [h0]; decide, by rw [h1]; decide⟩
    have hsq1 : ∀ z : ZMod 8, f2 z ≠ 0 → z ^ 2 = 1 := by
      intro z hz
      have hodd : z.val % 2 = 1 := by
        unfold f2 modPHom at hz
        rw [← ZMod.natCast_zmod_val z, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hz
        omega
      have hlt : z.val < 8 := ZMod.val_lt z
      have hcases : z.val = 1 ∨ z.val = 3 ∨ z.val = 5 ∨ z.val = 7 := by omega
      rw [← ZMod.natCast_zmod_val z]
      rcases hcases with h | h | h | h <;> (rw [h]; decide)
    rw [hsq1 (y 0) hy01_odd.1, hsq1 (y 1) hy01_odd.2, mul_one, mul_one] at heq
    have hval := congrArg ZMod.val heq
    simpa [← Nat.cast_add, ZMod.val_natCast] using hval
  · -- `d = 2`: evaluate `hQ0` at `ξ = ![2, 1, 0]` in `ZMod 32`!
    have heq := hQ0 ![2, 1, 0]
    have hpr := hprim ![2, 1, 0] (Or.inr (by simp [f2, modPHom]))
    set y := M0.mulVec ![2, 1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at heq
    -- RHS is `4 * (u' + v')`, divisible by 8 (since `u', v'` odd!), so `y 0` must be even (`y 0 = 2 * z`),
    -- hence `y 1` MUST be odd (by `hpr`), and `4 * (u z^2 + v y1^2) = 4 * (u' + v')` mod 32!
    -- Since `8 ∣ 4 * (u' + v')`, `z` must be ODD too, so `z^2 ≡ 1 (mod 8)` and `y1^2 ≡ 1 (mod 8)`!
    have hy0_even : f2 (y 0) = 0 := by
      have hmod2 : f2 ((u : ZMod 32) * y 0 ^ 2 + (2 : ZMod 32) ^ 2 * (v : ZMod 32) * y 1 ^ 2) =
          f2 ((u' : ZMod 32) * 2 ^ 2 + (2 : ZMod 32) ^ 2 * (v' : ZMod 32)) := congrArg f2 heq
      have h20 : f2 2 = 0 := by unfold f2 modPHom; rw [map_ofNat]; decide
      have hodd2 : ∀ n : ℕ, n % 2 = 1 → f2 (n : ZMod 32) = 1 := fun n hn => by
        unfold f2 modPHom; rw [map_natCast]; exact zmod2_of_odd hn
      simp only [map_add, map_mul, map_pow, h20, hodd2 u hu, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, add_zero, one_mul] at hmod2
      exact sq_eq_zero_iff.mp hmod2
    have hy1_odd : f2 (y 1) ≠ 0 := hpr.resolve_left (not_not.mpr hy0_even)
    -- Write `y 0 = 2 * z`
    have hy0_dvd : 2 ∣ (y 0).val := by
      unfold f2 modPHom at hy0_even
      rw [← ZMod.natCast_zmod_val (y 0), map_natCast, ZMod.natCast_eq_zero_iff] at hy0_even
      exact hy0_even
    rcases hy0_dvd with ⟨z, hz⟩
    have hy0_eq : y 0 = 2 * (z : ZMod 32) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (y 0), hz]
      push_cast; rfl
    rw [hy0_eq] at heq
    set D : ZMod 32 := (u : ZMod 32) * (z : ZMod 32) ^ 2 + (v : ZMod 32) * y 1 ^ 2 -
        ((u' : ZMod 32) + (v' : ZMod 32))
    have h4eq : (4 : ZMod 32) * D = 0 := by
      dsimp only [D]; linear_combination heq
    -- Cancel `4` in `ZMod 32` → equality in `ZMod 8`!
    have h8eq : (u : ZMod 8) * (z : ZMod 8) ^ 2 + (v : ZMod 8) * ((y 1).val : ZMod 8) ^ 2 =
        (u' : ZMod 8) + (v' : ZMod 8) := by
      have hdvd8 : 8 ∣ D.val := by
        have h2 : 32 ∣ 4 * D.val := (ZMod.natCast_eq_zero_iff (4 * D.val) 32).mp (by
          push_cast; rwa [ZMod.natCast_zmod_val])
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp h2
      have hcast0 : ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) D = 0 := by
        rw [← ZMod.natCast_zmod_val D, map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd8
      dsimp only [D] at hcast0
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at hcast0
      have hy1_cast : ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8) (y 1) = ((y 1).val : ZMod 8) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (y 1), map_natCast]
      rw [hy1_cast] at hcast0
      exact sub_eq_zero.mp hcast0
    -- Both `z` and `(y 1).val` are odd, so their squares mod 8 equal `1`!
    have hy1_val_odd : (y 1).val % 2 = 1 := by
      unfold f2 modPHom at hy1_odd
      rw [← ZMod.natCast_zmod_val (y 1), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hy1_odd
      omega
    have hz_odd : z % 2 = 1 := by
      have hmod2 : (u * z ^ 2 + v * (y 1).val ^ 2) % 8 = (u' + v') % 8 := by
        have h1 : ((u * z ^ 2 + v * (y 1).val ^ 2 : ℕ) : ZMod 8) = ((u' + v' : ℕ) : ZMod 8) := by
          push_cast; exact h8eq
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      have h2 : (u * z ^ 2 + v * (y 1).val ^ 2) % 2 = (u' + v') % 2 := by
        rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), hmod2, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
      have hsq : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := fun n => by
        rw [sq, Nat.mul_mod]; have := Nat.mod_two_eq_zero_or_one n; rcases this with h | h <;> rw [h]
      rw [Nat.add_mod, Nat.mul_mod u, Nat.mul_mod v, hsq z, hsq (y 1).val, hu, hv, hy1_val_odd] at h2
      omega
    have hsq8 : ∀ n : ℕ, n % 2 = 1 → (n : ZMod 8) ^ 2 = 1 := fun n hn => by
      rcases zmod8_odd_cases hn with h1 | h1 | h1 | h1 <;> (rw [h1]; decide)
    rw [hsq8 z hz_odd, hsq8 (y 1).val hy1_val_odd, mul_one, mul_one] at h8eq
    have hval := congrArg ZMod.val h8eq
    simpa [← Nat.cast_add, ZMod.val_natCast] using hval

end QuaternionRingsZn

end
