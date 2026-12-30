module

public import QuaternionRingsZn.TwoPowSetup

/-!
# Small Prime-Power Cases: `N 4 = 7` and `N 8 = 16` (`Proposition 20` of `arXiv:2612.46262`)

We prove `N 4 = 7` and `N 8 = 16` using:
- **Upper bounds**: explicit `Isometric` reductions using `isometric_swap`, `isometric_overlap`,
  `move_D`, `binary_move_A`, `binary_move_B`, `move_A_mod8`, and `move_C_mod8`.
- **Lower bounds**: pairwise distinctness of `((radBar k hk a b).card, primValues k hk a b)`,
  computed efficiently via the 8-element square-residue parameterization over `ZMod 4` and the
  27-element square-residue parameterization over `ZMod 8` (`x^2 ∈ {0, 1, 4} (mod 8)`).
-/

@[expose] public section

namespace QuaternionRingsZn

/-! ### Generic helper reducing `N (2 ^ k) = m` to covering + pairwise separation -/

lemma card_N_two_pow_of_reps {k m : ℕ} (hk : 2 ≤ k)
    (reps : Fin m → ZMod (2 ^ k) × ZMod (2 ^ k))
    (hcover : ∀ p : ZMod (2 ^ k) × ZMod (2 ^ k),
      ∃ i : Fin m, Isometric p.1 p.2 (reps i).1 (reps i).2)
    (hsep : ∀ i j : Fin m, i ≠ j →
      ¬ Isometric (reps i).1 (reps i).2 (reps j).1 (reps j).2) :
    N (2 ^ k) = m := by
  let f : Fin m → Quotient (quatSetoid (2 ^ k)) := fun i => Quotient.mk _ (reps i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hrel : (quatSetoid (2 ^ k)).r (reps i) (reps j) := Quotient.exact hij
    have hiso : Isometric (reps j).1 (reps j).2 (reps i).1 (reps i).2 :=
      (thm_isometry_criterion_proof k hk _ _ _ _).mp hrel
    exact hsep i j hne hiso.symm
  have hf_surj : Function.Surjective f := by
    intro x
    refine Quotient.inductionOn x fun p => ?_
    obtain ⟨i, hi⟩ := hcover p
    refine ⟨i, Quotient.sound ?_⟩
    exact (thm_isometry_criterion_proof k hk _ _ _ _).mpr hi
  unfold N
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)]
  simp

/-! ### Fast square-residue evaluation of `radBar` and `primValues` for `n = 4` and `n = 8` -/

private lemma iso_congr {n : ℕ} {a b c d a' b' c' d' : ZMod n}
    (h : Isometric a b c d) (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    Isometric a' b' c' d' := by
  subst h1 h2 h3 h4; exact h

/-- Fast computable `radBar 2` over `ZMod 4` via `mem_radBar_iff`. -/
def radBar4 (a b : ZMod 4) : Finset (Fin 3 → ZMod 2) :=
  let g : Fin 3 → ZMod 4 := ![a, b, -(a * b)]
  Finset.univ.filter fun w =>
    (∀ i : Fin 3, (g i).val % 2 = 1 → w i = 0) ∧
    (∑ i : Fin 3, if g i = 2 then w i else 0) = 0

private lemma valP2_four (x : ZMod 4) :
    (valP 2 2 x ≤ 0 ↔ x.val % 2 = 1) ∧ (valP 2 2 x = 1 ↔ x = 2) := by
  have hle : valP 2 2 x ≤ 2 := valP_le 2 2 Nat.prime_two (by decide) x
  have h1 : 1 ≤ valP 2 2 x ↔ 2 ∣ x.val := by
    simpa using (pow_dvd_val_iff_le_valP Nat.prime_two (by decide : 1 ≤ 2) 1 (by decide) x).symm
  have h2 : valP 2 2 x = 2 ↔ x = 0 := valP_eq_e_iff Nat.prime_two (by decide : 1 ≤ 2) x
  have hlt : x.val < 4 := ZMod.val_lt x
  constructor
  · omega
  · constructor
    · intro hv
      have hne0 : x ≠ 0 := fun h0 => by have := h2.mpr h0; omega
      have h2dvd : 2 ∣ x.val := h1.mp (by omega)
      have hval0 : x.val ≠ 0 := fun h0 => hne0 (ZMod.val_injective 4 (by simpa using h0))
      exact ZMod.val_injective 4 (by rw [show (2 : ZMod 4).val = 2 from rfl]; omega)
    · rintro rfl
      have h2dvd : 2 ∣ (2 : ZMod 4).val := by decide
      have hne0 : (2 : ZMod 4) ≠ 0 := by decide
      have h1' : 1 ≤ valP 2 2 (2 : ZMod 4) := h1.mpr h2dvd
      have h2' : valP 2 2 (2 : ZMod 4) ≠ 2 := fun h => hne0 (h2.mp h)
      omega

private lemma radBar_eq_radBar4 (a b : ZMod 4) : radBar 2 (by omega) a b = radBar4 a b := by
  ext w
  rw [mem_radBar_iff (k := 2) (by omega) a b]
  simp only [radBar4, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : ∀ x : ZMod 4, valP 2 2 x ≤ 2 - 2 ↔ x.val % 2 = 1 := fun x => (valP2_four x).1
  have h1 : ∀ x : ZMod 4, valP 2 2 x = 2 - 1 ↔ x = 2 := fun x => (valP2_four x).2
  simp only [h0, h1]

/-- `(x ^ 2, x mod 2)` for `x ∈ ZMod 4`: the two possible pairs `(0, 0)` and `(1, 1)`. -/
def sqPair4 (t : Fin 2) : ZMod 4 × ZMod 2 :=
  ![(0, 0), (1, 1)] t

/-- Compressed `primValues` over `ZMod 4` iterating over `Fin 3 → Fin 2` (8 elements). -/
def primValuesSq4 (a b : ZMod 4) : Finset (ZMod 4) :=
  ((Finset.univ : Finset (Fin 3 → Fin 2)).filter fun t =>
    (fun i => (sqPair4 (t i)).2) ∉ radBar4 a b).image
      (fun t => a * (sqPair4 (t 0)).1 + b * (sqPair4 (t 1)).1 - a * b * (sqPair4 (t 2)).1)

lemma primValues_eq_sq4 (a b : ZMod 4) :
    primValues 2 (by omega) a b = primValuesSq4 a b := by
  have hfwd : ∀ x : ZMod 4, ∃ t : Fin 2,
      x ^ 2 = (sqPair4 t).1 ∧ modPHom 2 2 (by omega) x = (sqPair4 t).2 := by
    intro x; fin_cases x
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  have hbwd : ∀ t : Fin 2, ∃ x : ZMod 4,
      x ^ 2 = (sqPair4 t).1 ∧ modPHom 2 2 (by omega) x = (sqPair4 t).2 := by
    intro t; fin_cases t
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  ext v
  simp only [primValues, primValuesSq4, radBar_eq_radBar4, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, QForm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose t ht1 ht2 using fun i => hfwd (x i)
    refine ⟨t, ?_, ?_⟩
    · have heq : (fun i => (sqPair4 (t i)).2) = (fun i => modPHom 2 2 (by omega) (x i)) := by
        ext i; exact (ht2 i).symm
      rw [heq]; exact hx
    · rw [← ht1 0, ← ht1 1, ← ht1 2]
  · rintro ⟨t, ht, rfl⟩
    choose x hx1 hx2 using fun i => hbwd (t i)
    refine ⟨x, ?_, ?_⟩
    · have heq : (fun i => modPHom 2 2 (by omega) (x i)) = (fun i => (sqPair4 (t i)).2) := by
        ext i; exact hx2 i
      rw [heq]; exact ht
    · rw [hx1 0, hx1 1, hx1 2]

/-- Combined invariant `((radBar4).card, primValuesSq4)` over `ZMod 4`. -/
def inv4 (a b : ZMod 4) : ℕ × Finset (ZMod 4) :=
  ((radBar4 a b).card, primValuesSq4 a b)

lemma inv4_preserved {a b c d : ZMod 4} (h : Isometric a b c d) :
    inv4 a b = inv4 c d := by
  unfold inv4
  rw [← radBar_eq_radBar4, ← radBar_eq_radBar4, ← primValues_eq_sq4, ← primValues_eq_sq4]
  have hp := radBar_card_preserved (k := 2) (by omega) h
  exact Prod.ext hp.1 hp.2

/-- Fast computable `radBar 3` over `ZMod 8` via `mem_radBar_iff`. -/
def radBar8 (a b : ZMod 8) : Finset (Fin 3 → ZMod 2) :=
  let g : Fin 3 → ZMod 8 := ![a, b, -(a * b)]
  Finset.univ.filter fun w =>
    (∀ i : Fin 3, (g i).val % 4 ≠ 0 → w i = 0) ∧
    (∑ i : Fin 3, if g i = 4 then w i else 0) = 0

private lemma valP2_eight (x : ZMod 8) :
    (valP 2 3 x ≤ 1 ↔ x.val % 4 ≠ 0) ∧ (valP 2 3 x = 2 ↔ x = 4) := by
  have hle : valP 2 3 x ≤ 3 := valP_le 2 3 Nat.prime_two (by decide) x
  have h2 : 2 ≤ valP 2 3 x ↔ 4 ∣ x.val := by
    simpa using (pow_dvd_val_iff_le_valP Nat.prime_two (by decide : 1 ≤ 3) 2 (by decide) x).symm
  have h3 : valP 2 3 x = 3 ↔ x = 0 := valP_eq_e_iff Nat.prime_two (by decide : 1 ≤ 3) x
  have hlt : x.val < 8 := ZMod.val_lt x
  constructor
  · omega
  · constructor
    · intro hv
      have hne0 : x ≠ 0 := fun h0 => by have := h3.mpr h0; omega
      have h4dvd : 4 ∣ x.val := h2.mp (by omega)
      have hval0 : x.val ≠ 0 := fun h0 => hne0 (ZMod.val_injective 8 (by simpa using h0))
      exact ZMod.val_injective 8 (by rw [show (4 : ZMod 8).val = 4 from rfl]; omega)
    · rintro rfl
      have h4dvd : 4 ∣ (4 : ZMod 8).val := by decide
      have hne0 : (4 : ZMod 8) ≠ 0 := by decide
      have h2' : 2 ≤ valP 2 3 (4 : ZMod 8) := h2.mpr h4dvd
      have h3' : valP 2 3 (4 : ZMod 8) ≠ 3 := fun h => hne0 (h3.mp h)
      omega

private lemma radBar_eq_radBar8 (a b : ZMod 8) : radBar 3 (by omega) a b = radBar8 a b := by
  ext w
  rw [mem_radBar_iff (k := 3) (by omega) a b]
  simp only [radBar8, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : ∀ x : ZMod 8, valP 2 3 x ≤ 3 - 2 ↔ x.val % 4 ≠ 0 := fun x => (valP2_eight x).1
  have h1 : ∀ x : ZMod 8, valP 2 3 x = 3 - 1 ↔ x = 4 := fun x => (valP2_eight x).2
  simp only [h0, h1]

/-- `(x ^ 2, x mod 2)` for `x ∈ ZMod 8`: the three possible pairs `(0, 0)`, `(4, 0)`, `(1, 1)`. -/
def sqPair8 (t : Fin 3) : ZMod 8 × ZMod 2 :=
  ![(0, 0), (4, 0), (1, 1)] t

/-- Compressed `primValues` over `ZMod 8` iterating over `Fin 3 → Fin 3` (27 elements). -/
def primValuesSq8 (a b : ZMod 8) : Finset (ZMod 8) :=
  ((Finset.univ : Finset (Fin 3 → Fin 3)).filter fun t =>
    (fun i => (sqPair8 (t i)).2) ∉ radBar8 a b).image
      (fun t => a * (sqPair8 (t 0)).1 + b * (sqPair8 (t 1)).1 - a * b * (sqPair8 (t 2)).1)

lemma primValues_eq_sq8 (a b : ZMod 8) :
    primValues 3 (by omega) a b = primValuesSq8 a b := by
  have hfwd : ∀ x : ZMod 8, ∃ t : Fin 3,
      x ^ 2 = (sqPair8 t).1 ∧ modPHom 2 3 (by omega) x = (sqPair8 t).2 := by
    intro x; fin_cases x
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  have hbwd : ∀ t : Fin 3, ∃ x : ZMod 8,
      x ^ 2 = (sqPair8 t).1 ∧ modPHom 2 3 (by omega) x = (sqPair8 t).2 := by
    intro t; fin_cases t
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  ext v
  simp only [primValues, primValuesSq8, radBar_eq_radBar8, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, QForm]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose t ht1 ht2 using fun i => hfwd (x i)
    refine ⟨t, ?_, ?_⟩
    · have heq : (fun i => (sqPair8 (t i)).2) = (fun i => modPHom 2 3 (by omega) (x i)) := by
        ext i; exact (ht2 i).symm
      rw [heq]; exact hx
    · rw [← ht1 0, ← ht1 1, ← ht1 2]
  · rintro ⟨t, ht, rfl⟩
    choose x hx1 hx2 using fun i => hbwd (t i)
    refine ⟨x, ?_, ?_⟩
    · have heq : (fun i => modPHom 2 3 (by omega) (x i)) = (fun i => (sqPair8 (t i)).2) := by
        ext i; exact hx2 i
      rw [heq]; exact ht
    · rw [hx1 0, hx1 1, hx1 2]

/-- Combined invariant `((radBar8).card, primValuesSq8)` over `ZMod 8`. -/
def inv8 (a b : ZMod 8) : ℕ × Finset (ZMod 8) :=
  ((radBar8 a b).card, primValuesSq8 a b)

lemma inv8_preserved {a b c d : ZMod 8} (h : Isometric a b c d) :
    inv8 a b = inv8 c d := by
  unfold inv8
  rw [← radBar_eq_radBar8, ← radBar_eq_radBar8, ← primValues_eq_sq8, ← primValues_eq_sq8]
  have hp := radBar_card_preserved (k := 3) (by omega) h
  exact Prod.ext hp.1 hp.2

/-! ### `N 4 = 7` (`Proposition 20`, first part) -/

/-- The 7 canonical representatives for `ZMod 4` (Table A2 of `arXiv:2612.46262`). -/
def reps4 : Fin 7 → ZMod 4 × ZMod 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (3, 3)]

lemma N_four : N 4 = 7 := by
  change N (2 ^ 2) = 7
  refine card_N_two_pow_of_reps (k := 2) (by omega) reps4 ?_ ?_
  · -- Upper bound: every `(a, b) ∈ (ZMod 4)^2` is isometric to one of the 7 reps
    have h22_02 : Isometric (2 : ZMod 4) 2 0 2 := by
      have h := (isometric_overlap 2 (by omega)).symm
      have h' : Isometric (2 : ZMod 4) 2 2 0 :=
        iso_congr (n := 4) h (by decide) (by decide) (by decide) (by decide)
      exact h'.trans (isometric_swap 2 0)
    have h13_11 : Isometric (1 : ZMod 4) 3 1 1 := by
      have h := move_D (k := 2) (r := 0) (isUnit_of_odd_nat (k := 2) (by omega) (n := 1) rfl)
        (1 : ZMod 4)
      have h' : Isometric (1 : ZMod 4) 1 1 3 :=
        iso_congr (n := 4) h (by decide) (by decide) (by decide) (by decide)
      exact h'.symm
    have h32_12 : Isometric (3 : ZMod 4) 2 1 2 := by
      have h := (move_C_mod8 (k := 2) (by omega) (s := 0) (d := 1) (by omega)
        (u := 1) (v := 1) rfl rfl).2 rfl
      have h' : Isometric (1 : ZMod 4) 2 3 2 :=
        iso_congr (n := 4) h (by decide) (by decide) (by decide) (by decide)
      exact h'.symm
    have hle : ∀ a b : ZMod 4, a.val ≤ b.val →
        ∃ i : Fin 7, Isometric a b (reps4 i).1 (reps4 i).2 := by
      intro a b hab
      have h4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
      rcases h4 a with rfl | rfl | rfl | rfl <;> rcases h4 b with rfl | rfl | rfl | rfl <;>
        try (exfalso; revert hab; decide)
      · exact ⟨0, Isometric.refl _ _⟩
      · exact ⟨1, Isometric.refl _ _⟩
      · exact ⟨2, Isometric.refl _ _⟩
      · exact ⟨3, Isometric.refl _ _⟩
      · exact ⟨4, Isometric.refl _ _⟩
      · exact ⟨5, Isometric.refl _ _⟩
      · exact ⟨4, h13_11⟩
      · exact ⟨2, h22_02⟩
      · exact ⟨5, (isometric_swap 2 3).trans h32_12⟩
      · exact ⟨6, Isometric.refl _ _⟩
    intro ⟨a, b⟩
    by_cases hab : a.val ≤ b.val
    · exact hle a b hab
    · obtain ⟨i, hi⟩ := hle b a (by omega)
      exact ⟨i, (isometric_swap a b).trans hi⟩
  · -- Lower bound: `inv4` is injective on `reps4`
    have hnodup : (List.ofFn fun i : Fin 7 => inv4 (reps4 i).1 (reps4 i).2).Nodup := by decide
    intro i j hne hiso
    have hget := List.nodup_iff_injective_get.mp hnodup
    have hlen : (List.ofFn fun idx : Fin 7 => inv4 (reps4 idx).1 (reps4 idx).2).length = 7 :=
      List.length_ofFn
    have h := hget (a₁ := ⟨i.val, by rw [hlen]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by rw [hlen]; exact j.isLt⟩)
      (by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact inv4_preserved hiso)
    exact hne (Fin.ext (by simpa using congrArg Fin.val h))

/-! ### `N 8 = 16` (`Proposition 20`, second part) -/

/-- The 16 canonical representatives for `ZMod 8` (Table A2 of `arXiv:2612.46262`). -/
def reps8 : Fin 16 → ZMod 8 × ZMod 8 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 1), (1, 2), (1, 4), (2, 2), (2, 3), (2, 4), (3, 3), (3, 4)]

private lemma inv8_nodup :
    (List.ofFn fun i : Fin 16 => inv8 (reps8 i).1 (reps8 i).2).Nodup := by
  decide

lemma reps8_not_isometric {i j : Fin 16} (hne : i ≠ j) :
    ¬ Isometric (reps8 i).1 (reps8 i).2 (reps8 j).1 (reps8 j).2 := by
  intro hiso
  have hget := List.nodup_iff_injective_get.mp inv8_nodup
  have hlen : (List.ofFn fun idx : Fin 16 => inv8 (reps8 idx).1 (reps8 idx).2).length = 16 :=
    List.length_ofFn
  have h := hget (a₁ := ⟨i.val, by rw [hlen]; exact i.isLt⟩)
    (a₂ := ⟨j.val, by rw [hlen]; exact j.isLt⟩)
    (by simp only [List.get_eq_getElem, List.getElem_ofFn]; exact inv8_preserved hiso)
  exact hne (Fin.ext (by simpa using congrArg Fin.val h))

/-- Explicit separation of `(1, 1)` and `(3, 3)` over `ZMod 8` (reused for `s = r = 0`!). -/
lemma not_isometric_eight_11_33 : ¬ Isometric (1 : ZMod 8) 1 3 3 :=
  reps8_not_isometric (i := 8) (j := 14) (by decide)

lemma N_eight : N 8 = 16 := by
  change N (2 ^ 3) = 16
  refine card_N_two_pow_of_reps (k := 3) (by omega) reps8 ?_ (fun _ _ h => reps8_not_isometric h)
  -- Helper moves over `ZMod 8`
  have hA0 : ∀ (u v : ℕ), u % 2 = 1 → v % 2 = 1 →
      Isometric (u : ZMod 8) (v : ZMod 8) (u : ZMod 8) ((v + 4 : ℕ) : ZMod 8) := by
    intro u v hu hv
    have h := (move_A_mod8 (k := 3) (by omega) (s := 0) (r := 0) (by omega) (by omega) hu hv).1
      (Or.inl rfl)
    simpa using h
  have hD0 : ∀ (u : ℕ) (b : ZMod 8), u % 2 = 1 →
      Isometric (u : ZMod 8) b (u : ZMod 8) (-(u : ZMod 8) * b) := by
    intro u b hu
    have h := move_D (k := 3) (r := 0) (isUnit_of_odd_nat (k := 3) (by omega) hu) b
    simpa [neg_mul] using h
  have hB1 : ∀ (u v : ℕ), u % 2 = 1 → v % 2 = 1 →
      Isometric (u : ZMod 8) (2 * (v : ZMod 8))
        ((u : ZMod 8) * (1 - 2 * (v : ZMod 8))) (2 * (v : ZMod 8)) := by
    intro u v hu hv
    have hw : IsUnit (1 - (2 : ZMod 8) ^ 1 * (v : ZMod 8) * 1 ^ 2) := by
      have : (1 - (2 : ZMod 8) ^ 1 * (v : ZMod 8) * 1 ^ 2) = (((9 - 2 * (v % 4)) : ℕ) : ZMod 8) := by
        have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
        have hvc : (v : ZMod 8) = ((v % 4 : ℕ) : ZMod 8) ∨
            (v : ZMod 8) = ((v % 4 + 4 : ℕ) : ZMod 8) := by
          have : v % 8 = v % 4 ∨ v % 8 = v % 4 + 4 := by omega
          rcases this with h | h
          · left; rw [← natCast_mod_eq_zmod 8 v, h]
          · right; rw [← natCast_mod_eq_zmod 8 v, h]
        rcases hv4 with h4 | h4 <;> rcases hvc with h8 | h8 <;>
          (rw [h8, h4]; decide)
      rw [this]
      exact isUnit_of_odd_nat (k := 3) (by omega) (by omega)
    have h := binary_move_B (k := 3) (by omega) (s := 0) (r := 1) (u := (u : ZMod 8))
      (v := (v : ZMod 8)) (y := 1) hw
    simpa using h
  -- Overlap `(4, 4) ~ (0, 4)`
  have h44_04 : Isometric (4 : ZMod 8) 4 0 4 := by
    have h := (isometric_overlap 3 (by omega)).symm
    have h' : Isometric (4 : ZMod 8) 4 4 0 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact h'.trans (isometric_swap 4 0)
  -- Class `(1, 1)`: `15, 17, 13, 51, 55, 35, 57`
  have h15_11 : Isometric (1 : ZMod 8) 5 1 1 := (hA0 1 1 rfl rfl).symm
  have h17_11 : Isometric (1 : ZMod 8) 7 1 1 := by
    have h' : Isometric (1 : ZMod 8) 1 1 7 :=
      iso_congr (n := 8) (hD0 1 1 rfl) (by decide) (by decide) (by decide) (by decide)
    exact h'.symm
  have h13_11 : Isometric (1 : ZMod 8) 3 1 1 := by
    have h' : Isometric (1 : ZMod 8) 3 1 7 :=
      iso_congr (n := 8) (hA0 1 3 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact h'.trans h17_11
  have h35_11 : Isometric (3 : ZMod 8) 5 1 1 := by
    have h1 : Isometric (3 : ZMod 8) 5 3 1 :=
      iso_congr (n := 8) (hA0 3 5 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact (h1.trans (isometric_swap 3 1)).trans h13_11
  have h55_11 : Isometric (5 : ZMod 8) 5 1 1 := by
    have h1 : Isometric (5 : ZMod 8) 5 5 1 :=
      iso_congr (n := 8) (hA0 5 5 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact (h1.trans (isometric_swap 5 1)).trans h15_11
  have h57_11 : Isometric (5 : ZMod 8) 7 1 1 := by
    have h1 : Isometric (5 : ZMod 8) 7 5 3 :=
      iso_congr (n := 8) (hA0 5 7 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact (h1.trans (isometric_swap 5 3)).trans h35_11
  -- Class `(3, 3)`: `37, 77`
  have h37_33 : Isometric (3 : ZMod 8) 7 3 3 := (hA0 3 3 rfl rfl).symm
  have h77_33 : Isometric (7 : ZMod 8) 7 3 3 := by
    have h1 : Isometric (7 : ZMod 8) 7 7 3 :=
      iso_congr (n := 8) (hA0 7 7 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact (h1.trans (isometric_swap 7 3)).trans h37_33
  -- Class `(1, 2)`: `16, 27, 36`
  have h16_12 : Isometric (1 : ZMod 8) 6 1 2 := by
    have h' : Isometric (1 : ZMod 8) 2 1 6 :=
      iso_congr (n := 8) (hD0 1 2 rfl) (by decide) (by decide) (by decide) (by decide)
    exact h'.symm
  have h27_12 : Isometric (2 : ZMod 8) 7 1 2 := by
    have h : Isometric (1 : ZMod 8) 2 7 2 :=
      iso_congr (n := 8) (hB1 1 1 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact (isometric_swap 2 7).trans h.symm
  have h36_12 : Isometric (3 : ZMod 8) 6 1 2 := by
    have h : Isometric (1 : ZMod 8) 6 3 6 :=
      iso_congr (n := 8) (hB1 1 3 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact h.symm.trans h16_12
  -- Class `(2, 3)`: `25, 56, 67`
  have h25_23 : Isometric (2 : ZMod 8) 5 2 3 := by
    have h : Isometric (3 : ZMod 8) 2 5 2 :=
      iso_congr (n := 8) (hB1 3 1 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact ((isometric_swap 2 5).trans h.symm).trans (isometric_swap 3 2)
  have h56_23 : Isometric (5 : ZMod 8) 6 2 3 := by
    have h : Isometric (5 : ZMod 8) 2 5 6 :=
      iso_congr (n := 8) (hD0 5 2 rfl) (by decide) (by decide) (by decide) (by decide)
    exact (h.symm.trans (isometric_swap 5 2)).trans h25_23
  have h67_23 : Isometric (6 : ZMod 8) 7 2 3 := by
    have h : Isometric (5 : ZMod 8) 6 7 6 :=
      iso_congr (n := 8) (hB1 5 3 rfl rfl) (by decide) (by decide) (by decide) (by decide)
    exact ((isometric_swap 6 7).trans h.symm).trans h56_23
  -- Class `(1, 4)` & `(3, 4)`: `45 ~ 14`, `47 ~ 34` via `move_C_mod8 (s = 0, d = 2)`
  have h45_14 : Isometric (4 : ZMod 8) 5 1 4 := by
    have h := (move_C_mod8 (k := 3) (by omega) (s := 0) (d := 2) (by omega)
      (u := 1) (v := 1) rfl rfl).1 (Or.inr rfl)
    have h' : Isometric (1 : ZMod 8) 4 5 4 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact (isometric_swap 4 5).trans h'.symm
  have h47_34 : Isometric (4 : ZMod 8) 7 3 4 := by
    have h := (move_C_mod8 (k := 3) (by omega) (s := 0) (d := 2) (by omega)
      (u := 3) (v := 1) rfl rfl).1 (Or.inr rfl)
    have h' : Isometric (3 : ZMod 8) 4 7 4 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact (isometric_swap 4 7).trans h'.symm
  -- Class `(2, 2)`: `26, 66` via `binary_move_A` and `binary_move_B` (`s = r = 1`)
  have h26_22 : Isometric (2 : ZMod 8) 6 2 2 := by
    have hw : IsUnit (1 - (2 : ZMod 8) ^ 1 * 1 * 1 ^ 2) := by
      have : (1 - (2 : ZMod 8) ^ 1 * 1 * 1 ^ 2) = ((7 : ℕ) : ZMod 8) := by decide
      rw [this]; exact isUnit_of_odd_nat (k := 3) (by omega) rfl
    have h := binary_move_A (k := 3) (by omega) (s := 1) (r := 1) (u := 1) (v := 1) (y := 1) hw
    have h' : Isometric (2 : ZMod 8) 2 2 6 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact h'.symm
  have h66_22 : Isometric (6 : ZMod 8) 6 2 2 := by
    have hw : IsUnit (1 - (2 : ZMod 8) ^ 1 * 3 * 1 ^ 2) := by
      have : (1 - (2 : ZMod 8) ^ 1 * 3 * 1 ^ 2) = ((3 : ℕ) : ZMod 8) := by decide
      rw [this]; exact isUnit_of_odd_nat (k := 3) (by omega) rfl
    have h := binary_move_B (k := 3) (by omega) (s := 1) (r := 1) (u := 1) (v := 3) (y := 1) hw
    have h' : Isometric (2 : ZMod 8) 6 6 6 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact h'.symm.trans h26_22
  -- Class `(2, 4)`: `46` via `move_C_mod8 (s = 1, d = 1)`
  have h46_24 : Isometric (4 : ZMod 8) 6 2 4 := by
    have h := (move_C_mod8 (k := 3) (by omega) (s := 1) (d := 1) (by omega)
      (u := 1) (v := 1) rfl rfl).2 rfl
    have h' : Isometric (2 : ZMod 8) 4 6 4 :=
      iso_congr (n := 8) h (by decide) (by decide) (by decide) (by decide)
    exact (isometric_swap 4 6).trans h'.symm
  have hle : ∀ a b : ZMod 8, a.val ≤ b.val →
      ∃ i : Fin 16, Isometric a b (reps8 i).1 (reps8 i).2 := by
    intro a b hab
    have h8 : ∀ x : ZMod 8, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
      decide
    rcases h8 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h8 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hab; decide)
    -- a = 0
    · exact ⟨0, Isometric.refl _ _⟩
    · exact ⟨1, Isometric.refl _ _⟩
    · exact ⟨2, Isometric.refl _ _⟩
    · exact ⟨3, Isometric.refl _ _⟩
    · exact ⟨4, Isometric.refl _ _⟩
    · exact ⟨5, Isometric.refl _ _⟩
    · exact ⟨6, Isometric.refl _ _⟩
    · exact ⟨7, Isometric.refl _ _⟩
    -- a = 1
    · exact ⟨8, Isometric.refl _ _⟩
    · exact ⟨9, Isometric.refl _ _⟩
    · exact ⟨8, h13_11⟩
    · exact ⟨10, Isometric.refl _ _⟩
    · exact ⟨8, h15_11⟩
    · exact ⟨9, h16_12⟩
    · exact ⟨8, h17_11⟩
    -- a = 2
    · exact ⟨11, Isometric.refl _ _⟩
    · exact ⟨12, Isometric.refl _ _⟩
    · exact ⟨13, Isometric.refl _ _⟩
    · exact ⟨12, h25_23⟩
    · exact ⟨11, h26_22⟩
    · exact ⟨9, h27_12⟩
    -- a = 3
    · exact ⟨14, Isometric.refl _ _⟩
    · exact ⟨15, Isometric.refl _ _⟩
    · exact ⟨8, h35_11⟩
    · exact ⟨9, h36_12⟩
    · exact ⟨14, h37_33⟩
    -- a = 4
    · exact ⟨4, h44_04⟩
    · exact ⟨10, h45_14⟩
    · exact ⟨13, h46_24⟩
    · exact ⟨15, h47_34⟩
    -- a = 5
    · exact ⟨8, h55_11⟩
    · exact ⟨12, h56_23⟩
    · exact ⟨8, h57_11⟩
    -- a = 6
    · exact ⟨11, h66_22⟩
    · exact ⟨12, h67_23⟩
    -- a = 7
    · exact ⟨14, h77_33⟩
  intro ⟨a, b⟩
  by_cases hab : a.val ≤ b.val
  · exact hle a b hab
  · obtain ⟨i, hi⟩ := hle b a (by omega)
    exact ⟨i, (isometric_swap a b).trans hi⟩

end QuaternionRingsZn

end
