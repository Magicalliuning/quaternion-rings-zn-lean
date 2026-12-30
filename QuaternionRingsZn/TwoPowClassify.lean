module

public import QuaternionRingsZn.SmallCases

/-!
# Complete Classification of Families over `ZMod (2 ^ k)` (`Theorem 19` of `arXiv:2612.46262`)

We prove Theorem 19 (`classCount2 k s r = R_table (min s 3) (min (r - s) 3) (min (k - r) 3)` for
all `k ≥ 4` and `0 ≤ s ≤ r ≤ k`):
- **Lifting bijection (`Lemma 13`)**: `classCount2 (k + 1) s r = classCount2 k s r` for `k ≥ 3`
  and `s ≤ r ≤ k - 3`, via `lift_isometric_two_pow`.
- **Uniform upper bounds (all 47 types of Table 1)**: a verified finite move-graph expansion
  `expandN` on the 16 odd residue pairs `{1, 3, 5, 7}^2` using precision reduction plus Moves
  `A, B, C, D, S`, certified in one shot by kernel `decide`.
- **Uniform lower bounds**:
  - For all 42 non-Hilbert types, closed-form bitmask formulas for `(I₁, I₂, I_+)` (depending
    only on `(min s 3, min (r - s) 3, min (k - r) 3)`), certified pairwise distinct on `repsTable`
    in one shot by kernel `decide`.
  - For the 5 Hilbert-symbol types `(0,0,3), (0,1,3), (1,0,3), (1,1,3), (1,2,3)` (reduced by
    `classCount2_lift` to the five concrete levels `k = 3, 4, 4, 5, 6`), elementary primitive
    isotropy `isIso2` (with one lift from `k = 5` to `k = 6` for `(1, 1, 3)`).
-/

@[expose] public section

namespace QuaternionRingsZn

/-! ### Families, class counts, and Table 1 (`R_table`) -/

/-- Equivalence relation `Isometric` on `(ZMod (2 ^ k))^2`. -/
def isoSetoid2 (k : ℕ) : Setoid (ZMod (2 ^ k) × ZMod (2 ^ k)) where
  r p q := Isometric p.1 p.2 q.1 q.2
  iseqv := ⟨fun _ => Isometric.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- The family `F_k(s, r)` of pairs `(a, b) ∈ (ZMod (2 ^ k))^2` with `valP 2 k a = s` and
`valP 2 k b = r`. -/
def family2 (k s r : ℕ) : Finset (ZMod (2 ^ k) × ZMod (2 ^ k)) :=
  Finset.univ.filter fun p => valP 2 k p.1 = s ∧ valP 2 k p.2 = r

/-- Number of `Isometric`-equivalence classes represented in `family2 k s r`. -/
noncomputable def classCount2 (k s r : ℕ) : ℕ :=
  letI := Classical.decEq (Quotient (isoSetoid2 k))
  ((family2 k s r).image (Quotient.mk (isoSetoid2 k))).card

/-- Canonical pair `(2 ^ s * u, 2 ^ r * v)` in `(ZMod (2 ^ k))^2`. -/
def famPair (k s r u v : ℕ) : ZMod (2 ^ k) × ZMod (2 ^ k) :=
  ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)), (2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k)))

/-- Odd residues mod 8 indexed by `Fin 4`: `0 ↦ 1, 1 ↦ 3, 2 ↦ 5, 3 ↦ 7`. -/
def odd8 (i : Fin 4) : ℕ := 2 * i.val + 1

/-- Map an odd natural number to its `Fin 4` index mod 8. -/
def toFin4 (n : ℕ) : Fin 4 := ⟨(n % 8) / 2, by omega⟩

lemma odd8_mod2 (i : Fin 4) : odd8 i % 2 = 1 := by
  unfold odd8; omega

lemma odd8_toFin4 {n : ℕ} (hn : n % 2 = 1) : odd8 (toFin4 n) = n % 8 := by
  unfold odd8 toFin4; dsimp only; omega

lemma famPair_mem_family2 {k s r u v : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hr : r ≤ k)
    (hu : u % 2 = 1) (hv : v % 2 = 1) :
    famPair k s r u v ∈ family2 k s r := by
  simp only [family2, famPair, Finset.mem_filter, Finset.mem_univ, true_and]
  have hval : ∀ (m w : ℕ), m ≤ k → w % 2 = 1 →
      valP 2 k ((2 : ZMod (2 ^ k)) ^ m * (w : ZMod (2 ^ k))) = m := by
    intro m w hm hw
    by_cases hlt : m < k
    · exact valP_pow_mul_unit Nat.prime_two hk m hm (isUnit_of_odd_nat hk hw)
    · have hmk : m = k := by omega
      subst hmk
      have h0 : ((2 : ZMod (2 ^ m)) ^ m) = 0 := by
        change ((2 : ℕ) : ZMod (2 ^ m)) ^ m = 0
        rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ m)
      rw [h0, zero_mul, valP_zero]
  exact ⟨hval s u hs hu, hval r v hr hv⟩

/-- Table 1 (`tab:regla`) of `arXiv:2612.46262`: `R_table sb db tb`. -/
def R_table (sb db tb : ℕ) : ℕ :=
  match db with
  | 0 =>
    match sb, tb with
    | 0, 3 => 2
    | 1, 3 => 2
    | 2, 2 => 3
    | 2, 3 => 3
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 3
    | 3, 3 => 6
    | _, _ => 0
  | 1 =>
    match sb, tb with
    | 0, 3 => 2
    | 1, 2 => 1
    | 1, 3 => 2
    | 2, 1 => 1
    | 2, 2 => 4
    | 2, 3 => 4
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 4
    | 3, 3 => 8
    | _, _ => 0
  | 2 =>
    match sb, tb with
    | 0, 2 => 3
    | 0, 3 => 3
    | 1, 1 => 2
    | 1, 2 => 2
    | 1, 3 => 4
    | 2, 0 => 2
    | 2, 1 => 2
    | 2, 2 => 4
    | 2, 3 => 4
    | 3, 0 => 2
    | 3, 1 => 2
    | 3, 2 => 4
    | 3, 3 => 8
    | _, _ => 0
  | _ =>
    match sb, tb with
    | 0, 0 => 4
    | 0, 1 => 4
    | 0, 2 => 6
    | 0, 3 => 6
    | 1, 0 => 4
    | 1, 1 => 4
    | 1, 2 => 4
    | 1, 3 => 8
    | 2, 0 => 4
    | 2, 1 => 4
    | 2, 2 => 8
    | 2, 3 => 8
    | 3, 0 => 4
    | 3, 1 => 4
    | 3, 2 => 8
    | 3, 3 => 16
    | _, _ => 0

/-- Admissible triples `(sb, db, tb) ∈ {0,1,2,3}^3` occurring for `k ≥ 4` (47 types). -/
def isAdmissible (sb db tb : ℕ) : Bool :=
  (sb == 3 || db == 3 || tb == 3) || (sb + db + tb ≥ 4)

/-- The 5 Hilbert-symbol types `(sb, db, tb)`. -/
def isHilbertType (sb db tb : ℕ) : Bool :=
  (sb == 0 && db == 0 && tb == 3) ||
  (sb == 0 && db == 1 && tb == 3) ||
  (sb == 1 && db == 0 && tb == 3) ||
  (sb == 1 && db == 1 && tb == 3) ||
  (sb == 1 && db == 2 && tb == 3)

/-- Canonical class representatives `(i, j) ∈ Fin 4 × Fin 4` (Table A1 of `arXiv:2612.46262`). -/
def repsTable (sb db tb : ℕ) : List (Fin 4 × Fin 4) :=
  match db with
  | 0 =>
    match sb, tb with
    | 0, 3 => [(0, 0), (1, 1)]
    | 1, 3 => [(0, 0), (0, 1)]
    | 2, 2 => [(0, 0), (0, 1), (1, 1)]
    | 2, 3 => [(0, 0), (0, 1), (1, 1)]
    | 3, 0 => [(0, 0)]
    | 3, 1 => [(0, 0)]
    | 3, 2 => [(0, 0), (0, 1), (1, 1)]
    | 3, 3 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3)]
    | _, _ => []
  | 1 =>
    match sb, tb with
    | 0, 3 => [(0, 0), (1, 0)]
    | 1, 2 => [(0, 0)]
    | 1, 3 => [(0, 0), (0, 1)]
    | 2, 1 => [(0, 0)]
    | 2, 2 => [(0, 0), (0, 1), (1, 0), (2, 0)]
    | 2, 3 => [(0, 0), (0, 1), (1, 0), (2, 0)]
    | 3, 0 => [(0, 0)]
    | 3, 1 => [(0, 0)]
    | 3, 2 => [(0, 0), (0, 1), (1, 0), (2, 0)]
    | 3, 3 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0), (2, 2)]
    | _, _ => []
  | 2 =>
    match sb, tb with
    | 0, 2 => [(0, 0), (1, 0), (1, 1)]
    | 0, 3 => [(0, 0), (1, 0), (1, 1)]
    | 1, 1 => [(0, 0), (1, 0)]
    | 1, 2 => [(0, 0), (1, 0)]
    | 1, 3 => [(0, 0), (0, 1), (1, 0), (1, 2)]
    | 2, 0 => [(0, 0), (1, 0)]
    | 2, 1 => [(0, 0), (1, 0)]
    | 2, 2 => [(0, 0), (0, 1), (1, 0), (1, 1)]
    | 2, 3 => [(0, 0), (0, 1), (1, 0), (1, 1)]
    | 3, 0 => [(0, 0), (1, 0)]
    | 3, 1 => [(0, 0), (1, 0)]
    | 3, 2 => [(0, 0), (0, 1), (1, 0), (1, 1)]
    | 3, 3 => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]
    | _, _ => []
  | _ =>
    match sb, tb with
    | 0, 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 0, 1 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 0, 2 => [(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)]
    | 0, 3 => [(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)]
    | 1, 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 1, 1 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 1, 2 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 1, 3 => [(0, 0), (0, 1), (1, 0), (1, 2), (2, 0), (2, 1), (3, 0), (3, 2)]
    | 2, 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 2, 1 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 2, 2 => [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]
    | 2, 3 => [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]
    | 3, 0 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 3, 1 => [(0, 0), (1, 0), (2, 0), (3, 0)]
    | 3, 2 => [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)]
    | 3, 3 =>
      [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3),
       (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
    | _, _ => []

private lemma repsTable_length_check :
    ∀ sb db tb : Fin 4, (repsTable sb.val db.val tb.val).length = R_table sb.val db.val tb.val := by
  decide

/-! ### Lifting Bijection (`Lemma 13`: `N_{k+1}(s, r) = N_k(s, r)` for `t ≥ 3`) -/

lemma famPair_isometric_of_mod_prec {k s r u v u' v' : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hr : r ≤ k)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (_hu' : u' % 2 = 1) (_hv' : v' % 2 = 1)
    (h1 : u % 2 ^ min 3 (k - s) = u' % 2 ^ min 3 (k - s))
    (h2 : v % 2 ^ min 3 (k - r) = v' % 2 ^ min 3 (k - r)) :
    Isometric (famPair k s r u v).1 (famPair k s r u v).2
      (famPair k s r u' v').1 (famPair k s r u' v').2 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hmod : ∀ (m w w' : ℕ), m ≤ k → w % 2 ^ min 3 (k - m) = w' % 2 ^ min 3 (k - m) →
      (w : ZMod (2 ^ k)).val % 2 ^ min 3 (k - m) = (w' : ZMod (2 ^ k)).val % 2 ^ min 3 (k - m) := by
    intro m w w' hm hw
    have hdvd : 2 ^ min 3 (k - m) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd w hdvd, Nat.mod_mod_of_dvd w' hdvd]
    exact hw
  exact isometric_of_mod_prec hk hs hr (isUnit_of_odd_nat hk hu) (isUnit_of_odd_nat hk hv)
    (hmod s u u' hs h1) (hmod r v v' hr h2)

/-- Every element of `family2 k s r` is isometric to `famPair k s r (odd8 i) (odd8 j)`. -/
lemma exists_famPair_isometric {k s r : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hr : r ≤ k)
    {p : ZMod (2 ^ k) × ZMod (2 ^ k)} (hp : p ∈ family2 k s r) :
    ∃ q : Fin 4 × Fin 4,
      Isometric p.1 p.2 (famPair k s r (odd8 q.1) (odd8 q.2)).1
        (famPair k s r (odd8 q.1) (odd8 q.2)).2 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  simp only [family2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hrep : ∀ (x : ZMod (2 ^ k)) (m : ℕ), m ≤ k → valP 2 k x = m →
      ∃ u : ZMod (2 ^ k), IsUnit u ∧ x = (2 : ZMod (2 ^ k)) ^ m * u ∧ u.val % 2 = 1 := by
    intro x m hm hx
    by_cases hlt : m < k
    · obtain ⟨u, hu, heq⟩ := exists_pow_mul_unit Nat.prime_two hk x
      rw [hx] at heq
      have hodd : u.val % 2 = 1 := by
        have hne := (isUnit_zmod_prime_pow_iff Nat.prime_two hk u).mp hu
        unfold modPHom at hne
        rw [← ZMod.natCast_zmod_val u, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hne
        omega
      exact ⟨u, hu, heq, hodd⟩
    · have hmk : m = k := by omega
      subst hmk
      have hx0 : x = 0 := (valP_eq_e_iff Nat.prime_two hk x).mp hx
      have h2k0 : (2 : ZMod (2 ^ m)) ^ m = 0 := by
        change ((2 : ℕ) : ZMod (2 ^ m)) ^ m = 0
        rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ m)
      refine ⟨1, isUnit_one, by rw [hx0, h2k0, zero_mul], ?_⟩
      have h2ge : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
      have h1val : (1 : ZMod (2 ^ m)).val = 1 := by
        have hc : (1 : ZMod (2 ^ m)) = ((1 : ℕ) : ZMod (2 ^ m)) := Nat.cast_one.symm
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1val]
  obtain ⟨u, hu, ha, hu_odd⟩ := hrep p.1 s hs hp.1
  obtain ⟨v, hv, hb, hv_odd⟩ := hrep p.2 r hr hp.2
  refine ⟨(toFin4 u.val, toFin4 v.val), ?_⟩
  rw [ha, hb]
  have hmod : ∀ (m : ℕ) (w : ZMod (2 ^ k)), m ≤ k → w.val % 2 = 1 →
      w.val % 2 ^ min 3 (k - m) = ((odd8 (toFin4 w.val) : ℕ) : ZMod (2 ^ k)).val % 2 ^ min 3 (k - m) := by
    intro m w hm hw
    have hdvd : 2 ^ min 3 (k - m) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have hdvd8 : 2 ^ min 3 (k - m) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, odd8_toFin4 hw, Nat.mod_mod_of_dvd _ hdvd8]
  exact isometric_of_mod_prec hk hs hr hu hv
    (hmod s u hs hu_odd) (hmod r v hr hv_odd)

/-- **Lemma 13 (`lem:lev`)**: Lifting bijection `N_{k+1}(s, r) = N_k(s, r)` for `k ≥ 3` and
`s ≤ r ≤ k - 3` (`t ≥ 3`). -/
theorem classCount2_lift {k s r : ℕ} (hk : 3 ≤ k) (hsr : s ≤ r) (hrt : r + 3 ≤ k) :
    classCount2 (k + 1) s r = classCount2 k s r := by
  let _ := Classical.decEq (Quotient (isoSetoid2 k))
  let _ := Classical.decEq (Quotient (isoSetoid2 (k + 1)))
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega)
  let proj : ZMod (2 ^ (k + 1)) →+* ZMod (2 ^ k) := ZMod.castHom hdvd (ZMod (2 ^ k))
  let projP : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)) → ZMod (2 ^ k) × ZMod (2 ^ k) :=
    fun p => (proj p.1, proj p.2)
  have hproj_valP : ∀ (x : ZMod (2 ^ (k + 1))) (m : ℕ), m < k →
      valP 2 (k + 1) x = m → valP 2 k (proj x) = m := by
    intro x m hm hx
    obtain ⟨u, hu, heq⟩ := exists_pow_mul_unit Nat.prime_two (by omega) x
    rw [hx] at heq
    have hproj_eq : proj x = ((2 : ℕ) : ZMod (2 ^ k)) ^ m * proj u := by
      rw [heq, map_mul, map_pow, map_natCast]
    rw [hproj_eq]
    exact valP_pow_mul_unit Nat.prime_two (by omega) m (le_of_lt hm) (hu.map proj)
  have hproj_iso : ∀ {a b c d : ZMod (2 ^ (k + 1))}, Isometric a b c d →
      Isometric (proj a) (proj b) (proj c) (proj d) := by
    rintro a b c d ⟨M, hM, hQ⟩
    refine ⟨M.map proj, ?_, fun ξ => ?_⟩
    · have hdet : (M.map proj).det = proj M.det := (RingHom.map_det proj M).symm
      rw [hdet]; exact hM.map proj
    · let ξ' : Fin 3 → ZMod (2 ^ (k + 1)) := fun i => ((ξ i).val : ZMod (2 ^ (k + 1)))
      have hξ' : ∀ i, proj (ξ' i) = ξ i := fun i => by
        simp [ξ', proj]
      have hmv : (M.map proj).mulVec ξ = fun i => proj (M.mulVec ξ' i) := by
        ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply,
          map_add, map_mul, hξ']
      have h := congrArg proj (hQ ξ')
      simp only [QForm, map_add, map_sub, map_mul, map_pow, hξ'] at h
      simpa [QForm, hmv] using h
  -- Define well-defined map on the image of `family2 (k + 1) s r`
  have hmap_well : ∀ p q : ZMod (2 ^ (k + 1)) × ZMod (2 ^ (k + 1)),
      (isoSetoid2 (k + 1)).r p q →
      Quotient.mk (isoSetoid2 k) (projP p) = Quotient.mk (isoSetoid2 k) (projP q) := by
    intro p q hpq
    exact Quotient.sound (hproj_iso hpq)
  let F : Quotient (isoSetoid2 (k + 1)) → Quotient (isoSetoid2 k) :=
    Quotient.lift (fun p => Quotient.mk (isoSetoid2 k) (projP p)) hmap_well
  unfold classCount2
  refine Finset.card_bij (fun c _ => F c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_image] at hc ⊢
    rcases hc with ⟨p, hp, rfl⟩
    refine ⟨projP p, ?_, rfl⟩
    simp only [family2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hproj_valP p.1 s (by omega) hp.1, hproj_valP p.2 r (by omega) hp.2⟩
  · intro c1 hc1 c2 hc2 hF
    simp only [Finset.mem_image] at hc1 hc2
    rcases hc1 with ⟨p1, hp1, rfl⟩
    rcases hc2 with ⟨p2, hp2, rfl⟩
    obtain ⟨q1, hq1⟩ := exists_famPair_isometric (by omega) (by omega) (by omega) hp1
    obtain ⟨q2, hq2⟩ := exists_famPair_isometric (by omega) (by omega) (by omega) hp2
    have hq1_proj : Isometric (proj p1.1) (proj p1.2)
        (famPair k s r (odd8 q1.1) (odd8 q1.2)).1 (famPair k s r (odd8 q1.1) (odd8 q1.2)).2 := by
      have h := hproj_iso hq1
      simpa [famPair, map_mul, map_pow, map_natCast, map_ofNat] using h
    have hq2_proj : Isometric (proj p2.1) (proj p2.2)
        (famPair k s r (odd8 q2.1) (odd8 q2.2)).1 (famPair k s r (odd8 q2.1) (odd8 q2.2)).2 := by
      have h := hproj_iso hq2
      simpa [famPair, map_mul, map_pow, map_natCast, map_ofNat] using h
    have hrel_k : Isometric (proj p1.1) (proj p1.2) (proj p2.1) (proj p2.2) := Quotient.exact hF
    have hfam_k : Isometric (famPair k s r (odd8 q1.1) (odd8 q1.2)).1
        (famPair k s r (odd8 q1.1) (odd8 q1.2)).2
        (famPair k s r (odd8 q2.1) (odd8 q2.2)).1
        (famPair k s r (odd8 q2.1) (odd8 q2.2)).2 :=
      hq1_proj.symm.trans (hrel_k.trans hq2_proj)
    have hfam_lift := lift_isometric_two_pow hk hsr hrt
      (odd8_mod2 q1.1) (odd8_mod2 q1.2) (odd8_mod2 q2.1) (odd8_mod2 q2.2) hfam_k
    exact Quotient.sound (hq1.trans (hfam_lift.trans hq2.symm))
  · intro c hc
    simp only [Finset.mem_image] at hc
    rcases hc with ⟨p, hp, rfl⟩
    obtain ⟨q, hq⟩ := exists_famPair_isometric (by omega) (by omega) (by omega) hp
    refine ⟨Quotient.mk (isoSetoid2 (k + 1)) (famPair (k + 1) s r (odd8 q.1) (odd8 q.2)),
      Finset.mem_image_of_mem _ (famPair_mem_family2 (by omega) (by omega) (by omega)
        (odd8_mod2 q.1) (odd8_mod2 q.2)), ?_⟩
    change Quotient.mk (isoSetoid2 k) (projP (famPair (k + 1) s r (odd8 q.1) (odd8 q.2))) =
      Quotient.mk (isoSetoid2 k) p
    have hproj_eq : projP (famPair (k + 1) s r (odd8 q.1) (odd8 q.2)) =
        famPair k s r (odd8 q.1) (odd8 q.2) := by
      simp [projP, famPair, map_mul, map_pow, map_natCast, map_ofNat]
    rw [hproj_eq]
    exact Quotient.sound hq.symm

/-- Iterated lifting: for `s ≤ r` and `r + 3 ≤ k`, `classCount2 k s r = classCount2 (r + 3) s r`. -/
lemma classCount2_eq_t3 {k s r : ℕ} (hsr : s ≤ r) (hrt : r + 3 ≤ k) :
    classCount2 k s r = classCount2 (r + 3) s r := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : r + 3 = k + 1
    · rw [← h]
    · have hle : r + 3 ≤ k := by omega
      rw [classCount2_lift (by omega) hsr hle, ih hle]

/-! ### Verified Finite Move Graph on `{1, 3, 5, 7}^2` (All 47 Upper Bounds) -/

/-- Direct move neighbors of `(i, j) ∈ Fin 4 × Fin 4` under precision reduction + Moves A, B, C, D, S. -/
def allMoves (sb db tb : ℕ) (p : Fin 4 × Fin 4) : List (Fin 4 × Fin 4) :=
  let u := odd8 p.1
  let v := odd8 p.2
  let m1 := min 3 (db + tb)
  let precU : List (Fin 4 × Fin 4) :=
    if m1 ≤ 1 then [(0, p.2), (1, p.2), (2, p.2), (3, p.2)]
    else if m1 == 2 then [(toFin4 (u + 4), p.2)]
    else []
  let precV : List (Fin 4 × Fin 4) :=
    if tb ≤ 1 then [(p.1, 0), (p.1, 1), (p.1, 2), (p.1, 3)]
    else if tb == 2 then [(p.1, toFin4 (v + 4))]
    else []
  let moveA : List (Fin 4 × Fin 4) :=
    if sb == 0 || sb == 2 then [(p.1, toFin4 (v + 4))]
    else if sb == 1 then [(p.1, toFin4 (v * (17 - 2 * u)))]
    else []
  let moveB : List (Fin 4 × Fin 4) :=
    if (sb == 0 && db == 0) || (sb + db == 2) then [(toFin4 (u + 4), p.2)]
    else if sb + db == 1 then [(toFin4 (u * (17 - 2 * v)), p.2)]
    else []
  let moveC : List (Fin 4 × Fin 4) :=
    if db == 0 || db == 2 then [(toFin4 (u + 4), toFin4 (v + 4))]
    else if db == 1 then [(toFin4 (u + 2 * v), toFin4 (v + 2 * u))]
    else []
  let moveD : List (Fin 4 × Fin 4) :=
    if sb == 0 then [(p.1, toFin4 (8 - (u * v) % 8))] else []
  let moveS : List (Fin 4 × Fin 4) :=
    if db == 0 then [(p.2, p.1)] else []
  precU ++ precV ++ moveA ++ moveB ++ moveC ++ moveD ++ moveS

/-- Expand a set of pairs by `n` steps of `allMoves`, deduplicating at each layer. -/
def expandN (n : ℕ) (sb db tb : ℕ) (L : List (Fin 4 × Fin 4)) : List (Fin 4 × Fin 4) :=
  match n with
  | 0 => L
  | n + 1 =>
    let cur := expandN n sb db tb L
    (cur ++ cur.flatMap (allMoves sb db tb)).eraseDups

/-- Soundness of `allMoves`: every neighbor `q ∈ allMoves sb db tb p` is `Isometric` to `p`. -/
lemma allMoves_sound {k s r : ℕ} (hk : 1 ≤ k) (hsr : s ≤ r) (hrk : r ≤ k)
    {p q : Fin 4 × Fin 4}
    (hq : q ∈ allMoves (min s 3) (min (r - s) 3) (min (k - r) 3) p) :
    Isometric (famPair k s r (odd8 p.1) (odd8 p.2)).1
      (famPair k s r (odd8 p.1) (odd8 p.2)).2
      (famPair k s r (odd8 q.1) (odd8 q.2)).1
      (famPair k s r (odd8 q.1) (odd8 q.2)).2 := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  set sb := min s 3
  set db := min (r - s) 3
  set tb := min (k - r) 3
  set u := odd8 p.1
  set v := odd8 p.2
  have hu : u % 2 = 1 := odd8_mod2 p.1
  have hv : v % 2 = 1 := odd8_mod2 p.2
  have hm1_eq : min 3 (k - s) = min 3 (db + tb) := by omega
  have hm2_eq : min 3 (k - r) = tb := by omega
  have hcongr8 : ∀ (w1 w2 : ℕ), w1 % 2 = 1 → w2 % 2 = 1 →
      Isometric (famPair k s r w1 w2).1 (famPair k s r w1 w2).2
        (famPair k s r (odd8 (toFin4 w1)) (odd8 (toFin4 w2))).1
        (famPair k s r (odd8 (toFin4 w1)) (odd8 (toFin4 w2))).2 := by
    intro w1 w2 hw1 hw2
    apply famPair_isometric_of_mod_prec hk (by omega) hrk hw1 hw2 (odd8_mod2 _) (odd8_mod2 _)
    · have hdvd : 2 ^ min 3 (k - s) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
      rw [odd8_toFin4 hw1, Nat.mod_mod_of_dvd w1 hdvd]
    · have hdvd : 2 ^ min 3 (k - r) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
      rw [odd8_toFin4 hw2, Nat.mod_mod_of_dvd w2 hdvd]
  simp only [allMoves, List.mem_append] at hq
  rcases hq with (((((hprecU | hprecV) | hA) | hB) | hC) | hD) | hS
  · -- Precision on `u`
    by_cases h1 : min 3 (db + tb) ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hprecU
      have hq2 : q.2 = p.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hprecU
        rcases hprecU with rfl | rfl | rfl | rfl <;> rfl
      apply famPair_isometric_of_mod_prec hk (by omega) hrk hu hv (odd8_mod2 q.1) (odd8_mod2 q.2)
      · have hle : min 3 (k - s) = 0 ∨ min 3 (k - s) = 1 := by omega
        rcases hle with hm | hm <;> rw [hm]
        · simp [Nat.mod_one]
        · simp [hu, odd8_mod2 q.1]
      · rw [hq2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hprecU
      by_cases h2 : (min 3 (db + tb) == 2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hprecU
        simp only [List.mem_singleton] at hprecU
        subst hprecU
        apply famPair_isometric_of_mod_prec hk (by omega) hrk hu hv (odd8_mod2 _) hv
        · have hm2 : min 3 (k - s) = 2 := by simp at h2; omega
          rw [hm2, odd8_toFin4 (by omega : (u + 4) % 2 = 1)]; omega
        · rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hprecU; simp at hprecU
  · -- Precision on `v`
    by_cases h1 : tb ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hprecV
      have hq1 : q.1 = p.1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hprecV
        rcases hprecV with rfl | rfl | rfl | rfl <;> rfl
      apply famPair_isometric_of_mod_prec hk (by omega) hrk hu hv (odd8_mod2 q.1) (odd8_mod2 q.2)
      · rw [hq1]
      · have hle : min 3 (k - r) = 0 ∨ min 3 (k - r) = 1 := by omega
        rcases hle with hm | hm <;> rw [hm]
        · simp [Nat.mod_one]
        · simp [hv, odd8_mod2 q.2]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hprecV
      by_cases h2 : (tb == 2) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hprecV
        simp only [List.mem_singleton] at hprecV
        subst hprecV
        apply famPair_isometric_of_mod_prec hk (by omega) hrk hu hv hu (odd8_mod2 _)
        · rfl
        · have hm2 : min 3 (k - r) = 2 := by simp at h2; omega
          rw [hm2, odd8_toFin4 (by omega : (v + 4) % 2 = 1)]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hprecV; simp at hprecV
  · -- Move A
    by_cases hs02 : (sb == 0 || sb == 2) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs02)] at hA
      simp only [List.mem_singleton] at hA
      subst hA
      have hs' : s = 0 ∨ s = 2 := by simp at hs02; omega
      have hstep := (move_A_mod8 hk (by omega) hrk hu hv).1 hs'
      have hred : Isometric (famPair k s r u (v + 4)).1 (famPair k s r u (v + 4)).2
          (famPair k s r u (odd8 (toFin4 (v + 4)))).1
          (famPair k s r u (odd8 (toFin4 (v + 4)))).2 := by
        apply famPair_isometric_of_mod_prec hk (by omega) hrk hu (by omega) hu (odd8_mod2 _) rfl
        have hdvd : 2 ^ min 3 (k - r) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
        rw [odd8_toFin4 (by omega : (v + 4) % 2 = 1), Nat.mod_mod_of_dvd (v + 4) hdvd]
      exact hstep.trans hred
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs02)] at hA
      by_cases hs1 : (sb == 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hs1)] at hA
        simp only [List.mem_singleton] at hA
        subst hA
        have hs' : s = 1 := by simp at hs1; omega
        have hstep := (move_A_mod8 hk (by omega) hrk hu hv).2 hs'
        have hu8 : u % 8 = u := by unfold u odd8; omega
        have hodd_w : (v * (17 - 2 * u)) % 2 = 1 := by
          have : u ≤ 7 := by unfold u odd8; omega
          have : (17 - 2 * u) % 2 = 1 := by omega
          rw [Nat.mul_mod, hv, this]
        have heq_w : (v * (17 - 2 * (u % 8))) % 8 = odd8 (toFin4 (v * (17 - 2 * u))) := by
          rw [hu8, odd8_toFin4 hodd_w]
        simpa [famPair, heq_w] using hstep
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hs1)] at hA; simp at hA
  · -- Move B (swap + Move A + swap)
    have hswap_step : ∀ {w : ℕ},
        Isometric (famPair k r s v u).1 (famPair k r s v u).2
          (famPair k r s v w).1 (famPair k r s v w).2 →
        Isometric (famPair k s r u v).1 (famPair k s r u v).2
          (famPair k s r w v).1 (famPair k s r w v).2 := fun h =>
      (isometric_swap _ _).trans (h.trans (isometric_swap _ _))
    by_cases hr02 : ((sb == 0 && db == 0) || (sb + db == 2)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr02)] at hB
      simp only [List.mem_singleton] at hB
      subst hB
      have hr' : r = 0 ∨ r = 2 := by simp at hr02; omega
      have hstep := hswap_step ((move_A_mod8 hk hrk (by omega) hv hu).1 hr')
      have hred : Isometric (famPair k s r (u + 4) v).1 (famPair k s r (u + 4) v).2
          (famPair k s r (odd8 (toFin4 (u + 4))) v).1
          (famPair k s r (odd8 (toFin4 (u + 4))) v).2 := by
        apply famPair_isometric_of_mod_prec hk (by omega) hrk (by omega) hv (odd8_mod2 _) hv
        · have hdvd : 2 ^ min 3 (k - s) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
          rw [odd8_toFin4 (by omega : (u + 4) % 2 = 1), Nat.mod_mod_of_dvd (u + 4) hdvd]
        · rfl
      exact hstep.trans hred
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr02)] at hB
      by_cases hr1 : (sb + db == 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hr1)] at hB
        simp only [List.mem_singleton] at hB
        subst hB
        have hr' : r = 1 := by simp at hr1; omega
        have hstep := hswap_step ((move_A_mod8 hk hrk (by omega) hv hu).2 hr')
        have hv8 : v % 8 = v := by unfold v odd8; omega
        have hodd_w : (u * (17 - 2 * v)) % 2 = 1 := by
          have : v ≤ 7 := by unfold v odd8; omega
          have : (17 - 2 * v) % 2 = 1 := by omega
          rw [Nat.mul_mod, hu, this]
        have heq_w : (u * (17 - 2 * (v % 8))) % 8 = odd8 (toFin4 (u * (17 - 2 * v))) := by
          rw [hv8, odd8_toFin4 hodd_w]
        simpa [famPair, heq_w] using hstep
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hr1)] at hB; simp at hB
  · -- Move C
    have hrs : s + (r - s) = r := by omega
    by_cases hd02 : (db == 0 || db == 2) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd02)] at hC
      simp only [List.mem_singleton] at hC
      subst hC
      have hd' : r - s = 0 ∨ r - s = 2 := by simp at hd02; omega
      have hstep := (move_C_mod8 hk (s := s) (d := r - s) (by omega) hu hv).1 hd'
      rw [hrs] at hstep
      exact hstep.trans (hcongr8 (u + 4) (v + 4) (by omega) (by omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd02)] at hC
      by_cases hd1 : (db == 1) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hd1)] at hC
        simp only [List.mem_singleton] at hC
        subst hC
        have hd' : r - s = 1 := by simp at hd1; omega
        have hstep := (move_C_mod8 hk (s := s) (d := r - s) (by omega) hu hv).2 hd'
        rw [hrs] at hstep
        exact hstep.trans (hcongr8 (u + 2 * v) (v + 2 * u) (by omega) (by omega))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hd1)] at hC; simp at hC
  · -- Move D (`s = 0`)
    by_cases hs0 : (sb == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs0)] at hD
      simp only [List.mem_singleton] at hD
      subst hD
      have hs' : s = 0 := by simp at hs0; omega
      subst hs'
      have hD' := move_D (k := k) (r := r) (isUnit_of_odd_nat hk hu) (v : ZMod (2 ^ k))
      have hneg_mod : (-( (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) )).val % 2 ^ min 3 (k - r) =
          ((odd8 (toFin4 (8 - (u * v) % 8)) : ℕ) : ZMod (2 ^ k)).val % 2 ^ min 3 (k - r) := by
        have hodd_uv : (u * v) % 2 = 1 := by rw [Nat.mul_mod, hu, hv]
        have hodd_neg : (8 - (u * v) % 8) % 2 = 1 := by omega
        rw [odd8_toFin4 hodd_neg]
        have hdvd : 2 ^ min 3 (k - r) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        have hcast : ∀ x : ZMod (2 ^ k), x.val % 2 ^ min 3 (k - r) =
            (ZMod.castHom hdvd (ZMod (2 ^ min 3 (k - r))) x).val := fun x => by
          conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.val_natCast]
        rw [hcast, hcast]
        congr 1
        simp only [map_neg, map_mul, map_natCast]
        have h8eq : (8 - (u * v) % 8) % 8 = 8 - (u * v) % 8 := by omega
        rw [h8eq]
        have hdvd8 : 2 ^ min 3 (k - r) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
        have h80 : (8 : ZMod (2 ^ min 3 (k - r))) = 0 := by
          change ((8 : ℕ) : ZMod (2 ^ min 3 (k - r))) = 0
          exact (ZMod.natCast_eq_zero_iff 8 _).mpr hdvd8
        have hmod_eq : (((u * v) % 8 : ℕ) : ZMod (2 ^ min 3 (k - r))) =
            (u : ZMod (2 ^ min 3 (k - r))) * (v : ZMod (2 ^ min 3 (k - r))) := by
          have h1 : (u : ZMod (2 ^ min 3 (k - r))) * (v : ZMod (2 ^ min 3 (k - r))) =
              (((u * v) % 8 : ℕ) : ZMod (2 ^ min 3 (k - r))) +
              (8 : ZMod (2 ^ min 3 (k - r))) * (((u * v) / 8 : ℕ) : ZMod (2 ^ min 3 (k - r))) := by
            have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ min 3 (k - r)))) (Nat.mod_add_div (u * v) 8).symm
            push_cast at h; exact h
          rw [h80, zero_mul, add_zero] at h1
          exact h1.symm
        have hsum : (((8 - (u * v) % 8 : ℕ) : ZMod (2 ^ min 3 (k - r)))) +
            (((u * v) % 8 : ℕ) : ZMod (2 ^ min 3 (k - r))) =
            (8 : ZMod (2 ^ min 3 (k - r))) := by
          have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ min 3 (k - r))))
            (show (8 - (u * v) % 8) + (u * v) % 8 = 8 by omega)
          push_cast at h; exact h
        rw [h80, hmod_eq] at hsum
        linear_combination -hsum
      have hred := isometric_of_mod_prec (s := 0) (r := r) hk (by omega) hrk (isUnit_of_odd_nat hk hu)
        ((isUnit_of_odd_nat hk hu).mul (isUnit_of_odd_nat hk hv)).neg rfl hneg_mod
      have hD'' : Isometric (famPair k 0 r u v).1 (famPair k 0 r u v).2
          ((2 : ZMod (2 ^ k)) ^ 0 * (u : ZMod (2 ^ k)))
          ((2 : ZMod (2 ^ k)) ^ r * (-((u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k))))) := by
        simpa [famPair, mul_neg, mul_comm, mul_left_comm, mul_assoc] using hD'
      exact hD''.trans hred
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs0)] at hD; simp at hD
  · -- Move S (`r = s`)
    by_cases hd0 : (db == 0) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd0)] at hS
      simp only [List.mem_singleton] at hS
      subst hS
      have hrs : r = s := by simp at hd0; omega
      subst hrs
      exact isometric_swap _ _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd0)] at hS; simp at hS

lemma expandN_sound {k s r : ℕ} (hk : 1 ≤ k) (hsr : s ≤ r) (hrk : r ≤ k)
    (L : List (Fin 4 × Fin 4)) :
    ∀ (n : ℕ) (p : Fin 4 × Fin 4),
      p ∈ expandN n (min s 3) (min (r - s) 3) (min (k - r) 3) L →
      ∃ q ∈ L,
        Isometric (famPair k s r (odd8 p.1) (odd8 p.2)).1
          (famPair k s r (odd8 p.1) (odd8 p.2)).2
          (famPair k s r (odd8 q.1) (odd8 q.2)).1
          (famPair k s r (odd8 q.1) (odd8 q.2)).2 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    exact ⟨p, hp, Isometric.refl _ _⟩
  | succ n ih =>
    intro p hp
    simp only [expandN, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hp
    rcases hp with hcur | ⟨p', hp', hmove⟩
    · exact ih p hcur
    · obtain ⟨q, hqL, hq_iso⟩ := ih p' hp'
      have hstep := allMoves_sound hk hsr hrk hmove
      exact ⟨q, hqL, hstep.symm.trans hq_iso⟩

/-- Kernel certificate: `expandN 6` from `repsTable` covers all 16 pairs for all 47 types! -/
private lemma upper_bounds_cert :
    ∀ sb db tb : Fin 4,
      isAdmissible sb.val db.val tb.val = true →
      ∀ p : Fin 4 × Fin 4,
        p ∈ expandN 6 sb.val db.val tb.val (repsTable sb.val db.val tb.val) := by
  decide

/-- Uniform upper bound `classCount2 k s r ≤ R_table (min s 3) (min (r - s) 3) (min (k - r) 3)`. -/
lemma classCount2_le_R_table {k s r : ℕ} (hk : 4 ≤ k) (hsr : s ≤ r) (hrk : r ≤ k) :
    classCount2 k s r ≤ R_table (min s 3) (min (r - s) 3) (min (k - r) 3) := by
  let _ := Classical.decEq (Quotient (isoSetoid2 k))
  set sb := min s 3
  set db := min (r - s) 3
  set tb := min (k - r) 3
  have hadm : isAdmissible sb db tb = true := by
    unfold isAdmissible
    simp only [sb, db, tb, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  let L := repsTable sb db tb
  have hlen : L.length = R_table sb db tb :=
    repsTable_length_check ⟨sb, by omega⟩ ⟨db, by omega⟩ ⟨tb, by omega⟩
  let qmap := Quotient.mk (isoSetoid2 k)
  let repSet : Finset (Quotient (isoSetoid2 k)) :=
    (L.map fun q => qmap (famPair k s r (odd8 q.1) (odd8 q.2))).toFinset
  have hsub : (family2 k s r).image qmap ⊆ repSet := by
    intro c hc
    simp only [Finset.mem_image] at hc
    rcases hc with ⟨p, hp, rfl⟩
    obtain ⟨p0, hp0⟩ := exists_famPair_isometric (by omega) (by omega) hrk hp
    have hmem : p0 ∈ expandN 6 sb db tb L :=
      upper_bounds_cert ⟨sb, by omega⟩ ⟨db, by omega⟩ ⟨tb, by omega⟩ hadm p0
    obtain ⟨q, hqL, hq_iso⟩ := expandN_sound (by omega) hsr hrk L 6 p0 hmem
    have hq_eq : qmap p = qmap (famPair k s r (odd8 q.1) (odd8 q.2)) :=
      Quotient.sound (hp0.trans hq_iso)
    rw [hq_eq]
    simp only [repSet, List.mem_toFinset, List.mem_map]
    exact ⟨q, hqL, rfl⟩
  calc classCount2 k s r
      = ((family2 k s r).image qmap).card := rfl
    _ ≤ repSet.card := Finset.card_le_card hsub
    _ ≤ (L.map fun q => qmap (famPair k s r (odd8 q.1) (odd8 q.2))).length := List.toFinset_card_le _
    _ = L.length := List.length_map _
    _ = R_table sb db tb := hlen

/-! ### Uniform Lower Bounds via Bitmask Formulas for `(I₁, I₂, I_+)` (42 Non-Hilbert Types) -/

/-- Exact 4-bit bitmask of odd residues in `invI1`: bit `j ∈ Fin 4` is set iff
`odd8 j % 2^m1` occurs as `(u s0 + 2^db v s1 - 2^rb u v s2) % 2^m1` (odd) for `s_i ∈ {0, 1, 4}`. -/
def invI1Mask (db rb m1 u v : ℕ) : Fin 4 → Bool := fun j =>
  let sq : Fin 3 → ℕ := ![0, 1, 4]
  let hit (t0 t1 t2 : Fin 3) : Bool :=
    let w := (u * sq t0 + 2 ^ db * v * sq t1 + (8 - (2 ^ rb * u * v) % 8) * sq t2) % 8
    w % 2 == 1 && w % 2 ^ m1 == odd8 j % 2 ^ m1
  (List.finRange 3).any fun t0 =>
    (List.finRange 3).any fun t1 =>
      (List.finRange 3).any fun t2 => hit t0 t1 t2

/-- Exact 4-bit bitmask of odd residues in `invI2`: bit `j ∈ Fin 4` is set iff
`odd8 j % 2^m2` occurs as `(2^db u s0 + v s1 - 2^sb u v s2) % 2^m2` (odd) for `s_i ∈ {0, 1, 4}`. -/
def invI2Mask (sb db m2 u v : ℕ) : Fin 4 → Bool := fun j =>
  let sq : Fin 3 → ℕ := ![0, 1, 4]
  let hit (t0 t1 t2 : Fin 3) : Bool :=
    let w := (2 ^ db * u * sq t0 + v * sq t1 + (8 - (2 ^ sb * u * v) % 8) * sq t2) % 8
    w % 2 == 1 && w % 2 ^ m2 == odd8 j % 2 ^ m2
  (List.finRange 3).any fun t0 =>
    (List.finRange 3).any fun t1 =>
      (List.finRange 3).any fun t2 => hit t0 t1 t2

/-- Combined invariant tuple `(I₁, I₂, I_+)` as a decidable triple depending only on `(sb, db, tb)`. -/
def invStd (sb db tb : ℕ) (p : Fin 4 × Fin 4) : (Fin 4 → Bool) × (Fin 4 → Bool) × ℕ :=
  let u := odd8 p.1
  let v := odd8 p.2
  let i1 := if 1 ≤ db + tb then invI1Mask db (min 3 (sb + db)) (min 3 (db + tb)) u v else fun _ => false
  let i2 := if 1 ≤ tb then invI2Mask sb db tb u v else fun _ => false
  let ip := if sb == 3 && (db == 0 || db == 2) && tb == 3 then (u + v) % 8 else 0
  (i1, i2, ip)

/-- Helper: `((2^m * w : ZMod (2^k)).val / 2^m) % 2^(min 3 (k-m))` and `valP 2 k (2^m * w) = m`
depend only on `w mod 8` when `m < k` and `3 ≤ k`. -/
private lemma div_pow_mod_of_mul_pow {k m : ℕ} (hk : 3 ≤ k) (hm : m < k) (w : ZMod (2 ^ k)) :
    (valP 2 k ((2 : ZMod (2 ^ k)) ^ m * w) = m ↔ w.val % 2 = 1) ∧
    (((2 : ZMod (2 ^ k)) ^ m * w).val / 2 ^ m) % 2 ^ min 3 (k - m) =
      (w.val % 8) % 2 ^ min 3 (k - m) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have hval : ((2 : ZMod (2 ^ k)) ^ m * w).val = 2 ^ m * (w.val % 2 ^ (k - m)) := by
    have hk_eq : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add]; congr 1; omega
    have h1 : ((2 : ZMod (2 ^ k)) ^ m * w).val = (2 ^ m * w.val) % (2 ^ m * 2 ^ (k - m)) := by
      rw [← hk_eq]
      conv_lhs => rw [← ZMod.natCast_zmod_val w]
      have : ((2 : ZMod (2 ^ k)) ^ m * (w.val : ZMod (2 ^ k))) = ((2 ^ m * w.val : ℕ) : ZMod (2 ^ k)) := by
        push_cast; rfl
      rw [this, ZMod.val_natCast]
    rw [h1, Nat.mul_mod_mul_left]
  constructor
  · constructor
    · intro hvp
      by_contra hne
      have h2dvd : 2 ∣ w.val := by omega
      have h2dvd_mod : 2 ∣ w.val % 2 ^ (k - m) := by
        have h2pow : 2 ∣ 2 ^ (k - m) := dvd_pow_self 2 (by omega)
        exact (Nat.dvd_mod_iff h2pow).mpr h2dvd
      have h2m1 : 2 ^ (m + 1) ∣ ((2 : ZMod (2 ^ k)) ^ m * w).val := by
        rw [hval, pow_succ]
        exact Nat.mul_dvd_mul_left (2 ^ m) h2dvd_mod
      have hle := (pow_dvd_val_iff_le_valP Nat.prime_two (by omega) (m + 1) (by omega) _).mp h2m1
      omega
    · intro hodd
      have hw_u : IsUnit w := by
        rw [isUnit_zmod_prime_pow_iff Nat.prime_two (by omega)]
        unfold modPHom
        rw [← ZMod.natCast_zmod_val w, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
        omega
      exact valP_pow_mul_unit Nat.prime_two (by omega) m (le_of_lt hm) hw_u
  · rw [hval, Nat.mul_div_cancel_left _ (by positivity)]
    have hdvd1 : 2 ^ min 3 (k - m) ∣ 2 ^ (k - m) := Nat.pow_dvd_pow 2 (min_le_right _ _)
    have hdvd2 : 2 ^ min 3 (k - m) ∣ 8 := Nat.pow_dvd_pow 2 (min_le_left _ _)
    rw [Nat.mod_mod_of_dvd _ hdvd1, Nat.mod_mod_of_dvd _ hdvd2]

private lemma sq_mod8_cases {k : ℕ} (hk : 3 ≤ k) :
    (∀ x : ZMod (2 ^ k), ∃ t : Fin 3, (x ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t) ∧
    (∀ t : Fin 3, ∃ x : ZMod (2 ^ k), (x ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have h8 : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk
  constructor
  · intro x
    have hval : (x ^ 2).val % 8 = (x.val * x.val) % 8 := by
      conv_lhs => rw [sq, ← ZMod.natCast_zmod_val x]
      have : ((x.val : ZMod (2 ^ k)) * (x.val : ZMod (2 ^ k))) = ((x.val * x.val : ℕ) : ZMod (2 ^ k)) := by
        push_cast; rfl
      rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
    rw [hval, Nat.mul_mod]
    have hcases : x.val % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases (x.val % 8)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  · intro t
    fin_cases t
    · refine ⟨0, ?_⟩; simp
    · refine ⟨1, ?_⟩
      have h2k : 1 < 2 ^ k := by
        have : 8 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
        omega
      have h1val : (1 : ZMod (2 ^ k)).val = 1 := by
        have hc : (1 : ZMod (2 ^ k)) = ((1 : ℕ) : ZMod (2 ^ k)) := Nat.cast_one.symm
        rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt h2k]
      simp [h1val]
    · refine ⟨2, ?_⟩
      have hval : ((2 : ZMod (2 ^ k)) ^ 2).val % 8 = 4 % 8 := by
        have : ((2 : ZMod (2 ^ k)) ^ 2) = ((4 : ℕ) : ZMod (2 ^ k)) := by norm_num
        rw [this, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8]
      simpa using hval

/-- Exact correspondence between `invI1` and `invI1Mask`. -/
lemma invI1_iff_mask {k s r u v : ℕ} (hk : 3 ≤ k) (hsr : s ≤ r) (_hrk : r ≤ k) (hsk : s < k)
    (j : Fin 4) :
    odd8 j % 2 ^ min 3 (k - s) ∈ invI1 k s (famPair k s r u v).1 (famPair k s r u v).2 ↔
      invI1Mask (min (r - s) 3) (min 3 (min s 3 + min (r - s) 3)) (min 3 (k - s)) u v j = true := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have h8 : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk
  set d := r - s
  have hrs : s + d = r := by omega
  have hQ_fac : ∀ x : Fin 3 → ZMod (2 ^ k),
      QForm (famPair k s r u v).1 (famPair k s r u v).2 x =
        (2 : ZMod (2 ^ k)) ^ s *
          ((u : ZMod (2 ^ k)) * x 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * x 1 ^ 2 -
            (2 : ZMod (2 ^ k)) ^ r * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2) := by
    intro x; simp only [QForm, famPair, ← hrs, pow_add]; ring
  have hmod8_w : ∀ (x : Fin 3 → ZMod (2 ^ k)) (t0 t1 t2 : Fin 3),
      (x 0 ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t0 →
      (x 1 ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t1 →
      (x 2 ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t2 →
      (((u : ZMod (2 ^ k)) * x 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * x 1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ r * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2).val % 8) =
        (u * (![0, 1, 4] : Fin 3 → ℕ) t0 + 2 ^ min d 3 * v * (![0, 1, 4] : Fin 3 → ℕ) t1 +
          (8 - (2 ^ min 3 (min s 3 + min d 3) * u * v) % 8) * (![0, 1, 4] : Fin 3 → ℕ) t2) % 8 := by
    intro x t0 t1 t2 h0 h1 h2
    let p8 : ZMod (2 ^ k) →+* ZMod 8 := ZMod.castHom h8 (ZMod 8)
    have hp8_val : ∀ z : ZMod (2 ^ k), z.val % 8 = (p8 z).val := fun z => by
      conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast]
    have hx_p8 : ∀ (i : Fin 3) (ti : Fin 3),
        (x i ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) ti →
        p8 (x i ^ 2) = (((![0, 1, 4] : Fin 3 → ℕ) ti : ℕ) : ZMod 8) := by
      intro i ti hti
      apply ZMod.val_injective 8
      rw [← hp8_val, hti, ZMod.val_natCast]
      fin_cases ti <;> decide
    have hpow2_8 : ∀ n : ℕ, (2 : ZMod 8) ^ n = (2 : ZMod 8) ^ min n 3 := by
      intro n
      by_cases hn : n < 3
      · rw [min_eq_left (by omega)]
      · rw [min_eq_right (by omega)]
        have h3 : (2 : ZMod 8) ^ 3 = 0 := by decide
        rw [show n = 3 + (n - 3) by omega, pow_add, h3, zero_mul]
    have hr_min : min r 3 = min 3 (min s 3 + min d 3) := by omega
    rw [hp8_val]
    have hcast : p8 ((u : ZMod (2 ^ k)) * x 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * x 1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ r * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2) =
        (((u * (![0, 1, 4] : Fin 3 → ℕ) t0 + 2 ^ min d 3 * v * (![0, 1, 4] : Fin 3 → ℕ) t1 +
          (8 - (2 ^ min 3 (min s 3 + min d 3) * u * v) % 8) * (![0, 1, 4] : Fin 3 → ℕ) t2 : ℕ)) : ZMod 8) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat,
        hx_p8 0 t0 h0, hx_p8 1 t1 h1, hx_p8 2 t2 h2, hpow2_8 d, hpow2_8 r, hr_min]
      push_cast
      have hneg : (((8 - (2 ^ min 3 (min s 3 + min d 3) * u * v) % 8 : ℕ) : ZMod 8)) =
          -((2 : ZMod 8) ^ min 3 (min s 3 + min d 3) * (u : ZMod 8) * (v : ZMod 8)) := by
        set c := 2 ^ min 3 (min s 3 + min d 3) * u * v
        have hsum : (((8 - c % 8 : ℕ) : ZMod 8)) + ((c % 8 : ℕ) : ZMod 8) = (8 : ZMod 8) := by
          have h := congrArg (fun n : ℕ => (n : ZMod 8)) (show (8 - c % 8) + c % 8 = 8 by omega)
          push_cast at h; exact h
        have hc8 : ((c % 8 : ℕ) : ZMod 8) = (c : ZMod 8) := natCast_mod_eq_zmod 8 c
        have h80 : (8 : ZMod 8) = 0 := rfl
        rw [hc8, h80] at hsum
        have hc_cast : (c : ZMod 8) = (2 : ZMod 8) ^ min 3 (min s 3 + min d 3) * (u : ZMod 8) * (v : ZMod 8) := by
          dsimp only [c]; push_cast; rfl
        rw [hc_cast] at hsum
        linear_combination hsum
      rw [hneg]; ring
    rw [hcast, ZMod.val_natCast]
  simp only [invI1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    invI1Mask, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, hvp, heq⟩
    rw [hQ_fac] at hvp heq
    have hd := div_pow_mod_of_mul_pow hk hsk
      ((u : ZMod (2 ^ k)) * x 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * x 1 ^ 2 -
        (2 : ZMod (2 ^ k)) ^ r * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2)
    have hodd : ((u : ZMod (2 ^ k)) * x 0 ^ 2 + (2 : ZMod (2 ^ k)) ^ d * (v : ZMod (2 ^ k)) * x 1 ^ 2 -
        (2 : ZMod (2 ^ k)) ^ r * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2).val % 2 = 1 :=
      hd.1.mp hvp
    rw [hd.2] at heq
    obtain ⟨t0, ht0⟩ := (sq_mod8_cases hk).1 (x 0)
    obtain ⟨t1, ht1⟩ := (sq_mod8_cases hk).1 (x 1)
    obtain ⟨t2, ht2⟩ := (sq_mod8_cases hk).1 (x 2)
    have hm8 := hmod8_w x t0 t1 t2 ht0 ht1 ht2
    refine ⟨t0, t1, t2, ?_, ?_⟩
    · rw [← hm8]; omega
    · rw [← hm8]; exact heq
  · rintro ⟨t0, t1, t2, hodd, heq⟩
    obtain ⟨x0, hx0⟩ := (sq_mod8_cases hk).2 t0
    obtain ⟨x1, hx1⟩ := (sq_mod8_cases hk).2 t1
    obtain ⟨x2, hx2⟩ := (sq_mod8_cases hk).2 t2
    let x : Fin 3 → ZMod (2 ^ k) := ![x0, x1, x2]
    refine ⟨x, ?_, ?_⟩
    · rw [hQ_fac]
      have hm8 := hmod8_w x t0 t1 t2 (by simpa [x] using hx0) (by simpa [x] using hx1) (by simpa [x] using hx2)
      exact (div_pow_mod_of_mul_pow hk hsk _).1.mpr (by omega)
    · rw [hQ_fac]
      have hm8 := hmod8_w x t0 t1 t2 (by simpa [x] using hx0) (by simpa [x] using hx1) (by simpa [x] using hx2)
      rw [(div_pow_mod_of_mul_pow hk hsk _).2, hm8]
      exact heq

/-- Exact correspondence between `invI2` and `invI2Mask` (for `r < k`). -/
lemma invI2_iff_mask {k s r u v : ℕ} (hk : 3 ≤ k) (hsr : s ≤ r) (hrk : r < k)
    (hu : u % 2 = 1) (j : Fin 4) :
    odd8 j % 2 ^ min 3 (k - r) ∈ invI2 k r (famPair k s r u v).1 (famPair k s r u v).2 ↔
      invI2Mask (min s 3) (min (r - s) 3) (min 3 (k - r)) u v j = true := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have h8 : 8 ∣ 2 ^ k := by simpa using Nat.pow_dvd_pow 2 hk
  set d := r - s
  have hrs : s + d = r := by omega
  -- Characterize `x ∈ kernelSet2 k r (2^s u) (2^r v)` as `∃ x0', x 0 = 2^d * x0'`
  have hker : ∀ x : Fin 3 → ZMod (2 ^ k),
      x ∈ kernelSet2 k r (famPair k s r u v).1 (famPair k s r u v).2 ↔
        ∃ x0' : ZMod (2 ^ k), x 0 = (2 : ZMod (2 ^ k)) ^ d * x0' := by
    intro x
    have hpow : (2 : ZMod (2 ^ k)) ^ (k - 1 - r) * 2 = (2 : ZMod (2 ^ k)) ^ (k - r) := by
      rw [mul_comm, ← pow_succ']; congr 1; omega
    have h2k0 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
      change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
      rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
    have hmem : x ∈ kernelSet2 k r (famPair k s r u v).1 (famPair k s r u v).2 ↔
        (2 : ZMod (2 ^ k)) ^ (k - r) * ((famPair k s r u v).1 * x 0) = 0 := by
      simp only [kernelSet2, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : ∀ y, (2 : ZMod (2 ^ k)) ^ (k - 1 - r) * (2 * BForm (famPair k s r u v).1 (famPair k s r u v).2 x y) =
          (2 : ZMod (2 ^ k)) ^ (k - r) * BForm (famPair k s r u v).1 (famPair k s r u v).2 x y :=
        fun y => by rw [← mul_assoc, hpow]
      simp_rw [hmul]
      constructor
      · intro h; have := h ![1, 0, 0]; simpa [BForm] using this
      · intro h0 y
        have h1 : (2 : ZMod (2 ^ k)) ^ (k - r) * ((famPair k s r u v).2 * x 1) = 0 := by
          simp only [famPair]
          have hkr : (2 : ZMod (2 ^ k)) ^ (k - r) * (2 : ZMod (2 ^ k)) ^ r = (2 : ZMod (2 ^ k)) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrk)]
          have : (2 : ZMod (2 ^ k)) ^ (k - r) * ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k)) * x 1) =
              ((2 : ZMod (2 ^ k)) ^ (k - r) * (2 : ZMod (2 ^ k)) ^ r) * ((v : ZMod (2 ^ k)) * x 1) := by ring
          rw [this, hkr, h2k0, zero_mul]
        have h2 : (2 : ZMod (2 ^ k)) ^ (k - r) * (((famPair k s r u v).1 * (famPair k s r u v).2) * x 2) = 0 := by
          simp only [famPair]
          have hkr : (2 : ZMod (2 ^ k)) ^ (k - r) * (2 : ZMod (2 ^ k)) ^ r = (2 : ZMod (2 ^ k)) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hrk)]
          have : (2 : ZMod (2 ^ k)) ^ (k - r) *
              ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * ((2 : ZMod (2 ^ k)) ^ r * (v : ZMod (2 ^ k))) * x 2) =
              ((2 : ZMod (2 ^ k)) ^ (k - r) * (2 : ZMod (2 ^ k)) ^ r) *
                ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2) := by ring
          rw [this, hkr, h2k0, zero_mul]
        simp only [BForm]
        linear_combination y 0 * h0 + y 1 * h1 - y 2 * h2
    rw [hmem]
    simp only [famPair]
    have hunit_u : IsUnit (u : ZMod (2 ^ k)) := isUnit_of_odd_nat (by omega) hu
    have hrew : (2 : ZMod (2 ^ k)) ^ (k - r) * ((2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * x 0) =
        (u : ZMod (2 ^ k)) * (((2 : ℕ) : ZMod (2 ^ k)) ^ (k - d) * x 0) := by
      have hkd : (2 : ZMod (2 ^ k)) ^ (k - r) * (2 : ZMod (2 ^ k)) ^ s = (2 : ZMod (2 ^ k)) ^ (k - d) := by
        rw [← pow_add]; congr 1; omega
      rw [Nat.cast_ofNat, ← hkd]; ring
    rw [hrew, hunit_u.mul_right_eq_zero,
      pow_mul_eq_zero_iff Nat.prime_two (by omega) d (by omega),
      ← pow_dvd_val_iff_le_valP Nat.prime_two (by omega) d (by omega)]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(q : ZMod (2 ^ k)), ?_⟩
      rw [← ZMod.natCast_zmod_val (x 0), hq]; push_cast; rfl
    · rintro ⟨x0', hx0'⟩
      have hdvd_val : 2 ^ d ∣ ((2 : ZMod (2 ^ k)) ^ d * x0').val := by
        rw [← ZMod.natCast_zmod_val x0']
        have : (2 : ZMod (2 ^ k)) ^ d * (x0'.val : ZMod (2 ^ k)) = ((2 ^ d * x0'.val : ℕ) : ZMod (2 ^ k)) := by
          push_cast; rfl
        rw [this, ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))).mpr (dvd_mul_right _ _)
      rw [hx0']; exact hdvd_val
  have hQ_fac : ∀ (x0' x1 x2 : ZMod (2 ^ k)),
      QForm (famPair k s r u v).1 (famPair k s r u v).2 ![(2 : ZMod (2 ^ k)) ^ d * x0', x1, x2] =
        (2 : ZMod (2 ^ k)) ^ r *
          ((2 : ZMod (2 ^ k)) ^ d * (u : ZMod (2 ^ k)) * x0' ^ 2 + (v : ZMod (2 ^ k)) * x1 ^ 2 -
            (2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x2 ^ 2) := by
    intro x0' x1 x2
    simp only [QForm, famPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vecTail_cons, vecHead_cons, ← hrs, pow_add]
    ring
  have hmod8_w : ∀ (x0' x1 x2 : ZMod (2 ^ k)) (t0 t1 t2 : Fin 3),
      (x0' ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t0 →
      (x1 ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t1 →
      (x2 ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) t2 →
      (((2 : ZMod (2 ^ k)) ^ d * (u : ZMod (2 ^ k)) * x0' ^ 2 + (v : ZMod (2 ^ k)) * x1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x2 ^ 2).val % 8) =
        (2 ^ min d 3 * u * (![0, 1, 4] : Fin 3 → ℕ) t0 + v * (![0, 1, 4] : Fin 3 → ℕ) t1 +
          (8 - (2 ^ min s 3 * u * v) % 8) * (![0, 1, 4] : Fin 3 → ℕ) t2) % 8 := by
    intro x0' x1 x2 t0 t1 t2 h0 h1 h2
    let p8 : ZMod (2 ^ k) →+* ZMod 8 := ZMod.castHom h8 (ZMod 8)
    have hp8_val : ∀ z : ZMod (2 ^ k), z.val % 8 = (p8 z).val := fun z => by
      conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.val_natCast]
    have hx_p8 : ∀ (z : ZMod (2 ^ k)) (ti : Fin 3),
        (z ^ 2).val % 8 = (![0, 1, 4] : Fin 3 → ℕ) ti →
        p8 (z ^ 2) = (((![0, 1, 4] : Fin 3 → ℕ) ti : ℕ) : ZMod 8) := by
      intro z ti hti
      apply ZMod.val_injective 8
      rw [← hp8_val, hti, ZMod.val_natCast]
      fin_cases ti <;> decide
    have hpow2_8 : ∀ n : ℕ, (2 : ZMod 8) ^ n = (2 : ZMod 8) ^ min n 3 := by
      intro n
      by_cases hn : n < 3
      · rw [min_eq_left (by omega)]
      · rw [min_eq_right (by omega)]
        have h3 : (2 : ZMod 8) ^ 3 = 0 := by decide
        rw [show n = 3 + (n - 3) by omega, pow_add, h3, zero_mul]
    rw [hp8_val]
    have hcast : p8 ((2 : ZMod (2 ^ k)) ^ d * (u : ZMod (2 ^ k)) * x0' ^ 2 + (v : ZMod (2 ^ k)) * x1 ^ 2 -
          (2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x2 ^ 2) =
        (((2 ^ min d 3 * u * (![0, 1, 4] : Fin 3 → ℕ) t0 + v * (![0, 1, 4] : Fin 3 → ℕ) t1 +
          (8 - (2 ^ min s 3 * u * v) % 8) * (![0, 1, 4] : Fin 3 → ℕ) t2 : ℕ)) : ZMod 8) := by
      simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat,
        hx_p8 x0' t0 h0, hx_p8 x1 t1 h1, hx_p8 x2 t2 h2, hpow2_8 d, hpow2_8 s]
      push_cast
      have hneg : (((8 - (2 ^ min s 3 * u * v) % 8 : ℕ) : ZMod 8)) =
          -((2 : ZMod 8) ^ min s 3 * (u : ZMod 8) * (v : ZMod 8)) := by
        set c := 2 ^ min s 3 * u * v
        have hsum : (((8 - c % 8 : ℕ) : ZMod 8)) + ((c % 8 : ℕ) : ZMod 8) = (8 : ZMod 8) := by
          have h := congrArg (fun n : ℕ => (n : ZMod 8)) (show (8 - c % 8) + c % 8 = 8 by omega)
          push_cast at h; exact h
        have hc8 : ((c % 8 : ℕ) : ZMod 8) = (c : ZMod 8) := natCast_mod_eq_zmod 8 c
        have h80 : (8 : ZMod 8) = 0 := rfl
        rw [hc8, h80] at hsum
        have hc_cast : (c : ZMod 8) = (2 : ZMod 8) ^ min s 3 * (u : ZMod 8) * (v : ZMod 8) := by
          dsimp only [c]; push_cast; rfl
        rw [hc_cast] at hsum
        linear_combination hsum
      rw [hneg]; ring
    rw [hcast, ZMod.val_natCast]
  simp only [invI2, Finset.mem_image, Finset.mem_filter, invI2Mask,
    List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨x, ⟨hxker, hvp⟩, heq⟩
    obtain ⟨x0', hx0'⟩ := (hker x).mp hxker
    have hx_eq : x = ![(2 : ZMod (2 ^ k)) ^ d * x0', x 1, x 2] := by
      ext i; fin_cases i
      · exact hx0'
      · rfl
      · rfl
    rw [hx_eq, hQ_fac] at hvp heq
    have hd := div_pow_mod_of_mul_pow hk hrk
      ((2 : ZMod (2 ^ k)) ^ d * (u : ZMod (2 ^ k)) * x0' ^ 2 + (v : ZMod (2 ^ k)) * x 1 ^ 2 -
        (2 : ZMod (2 ^ k)) ^ s * (u : ZMod (2 ^ k)) * (v : ZMod (2 ^ k)) * x 2 ^ 2)
    have hodd := hd.1.mp hvp
    rw [hd.2] at heq
    obtain ⟨t0, ht0⟩ := (sq_mod8_cases hk).1 x0'
    obtain ⟨t1, ht1⟩ := (sq_mod8_cases hk).1 (x 1)
    obtain ⟨t2, ht2⟩ := (sq_mod8_cases hk).1 (x 2)
    have hm8 := hmod8_w x0' (x 1) (x 2) t0 t1 t2 ht0 ht1 ht2
    refine ⟨t0, t1, t2, ?_, ?_⟩
    · rw [← hm8]; omega
    · rw [← hm8]; exact heq
  · rintro ⟨t0, t1, t2, hodd, heq⟩
    obtain ⟨x0', hx0'⟩ := (sq_mod8_cases hk).2 t0
    obtain ⟨x1, hx1⟩ := (sq_mod8_cases hk).2 t1
    obtain ⟨x2, hx2⟩ := (sq_mod8_cases hk).2 t2
    let x : Fin 3 → ZMod (2 ^ k) := ![(2 : ZMod (2 ^ k)) ^ d * x0', x1, x2]
    refine ⟨x, ⟨(hker x).mpr ⟨x0', rfl⟩, ?_⟩, ?_⟩
    · rw [hQ_fac]
      have hm8 := hmod8_w x0' x1 x2 t0 t1 t2 hx0' hx1 hx2
      exact (div_pow_mod_of_mul_pow hk hrk _).1.mpr (by omega)
    · rw [hQ_fac]
      have hm8 := hmod8_w x0' x1 x2 t0 t1 t2 hx0' hx1 hx2
      rw [(div_pow_mod_of_mul_pow hk hrk _).2, hm8]
      exact heq

/-- Soundness of `invStd`: isometric pairs in `family2 k s r` have equal `invStd`. -/
lemma invStd_preserved {k s r : ℕ} (hk : 4 ≤ k) (hsr : s ≤ r) (hrk : r ≤ k)
    {p q : Fin 4 × Fin 4}
    (hiso : Isometric (famPair k s r (odd8 p.1) (odd8 p.2)).1
      (famPair k s r (odd8 p.1) (odd8 p.2)).2
      (famPair k s r (odd8 q.1) (odd8 q.2)).1
      (famPair k s r (odd8 q.1) (odd8 q.2)).2) :
    invStd (min s 3) (min (r - s) 3) (min (k - r) 3) p =
      invStd (min s 3) (min (r - s) 3) (min (k - r) 3) q := by
  set sb := min s 3
  set db := min (r - s) 3
  set tb := min (k - r) 3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only [invStd]
    split_ifs with h1
    · funext j
      have hsk : s < k := by omega
      have hmin : min 3 (db + tb) = min 3 (k - s) := by omega
      rw [hmin, Bool.eq_iff_iff,
        ← invI1_iff_mask (by omega) hsr hrk hsk j,
        ← invI1_iff_mask (by omega) hsr hrk hsk j,
        invI1_preserved hiso]
    · rfl
  · dsimp only [invStd]
    split_ifs with h2
    · funext j
      have hrk' : r < k := by omega
      have hmin : tb = min 3 (k - r) := by omega
      rw [hmin, Bool.eq_iff_iff,
        ← invI2_iff_mask (by omega) hsr hrk' (odd8_mod2 p.1) j,
        ← invI2_iff_mask (by omega) hsr hrk' (odd8_mod2 q.1) j,
        invI2_preserved hiso]
    · rfl
  · dsimp only [invStd]
    split_ifs with h3
    · have hs3 : 3 ≤ s := by simp at h3; omega
      have hd02 : r - s = 0 ∨ r - s = 2 := by simp at h3; omega
      have ht3 : s + (r - s) + 3 ≤ k := by simp at h3; omega
      have hrs : s + (r - s) = r := by omega
      have hiso' : Isometric ((2 : ZMod (2 ^ k)) ^ s * (odd8 p.1 : ZMod (2 ^ k)))
          ((2 : ZMod (2 ^ k)) ^ (s + (r - s)) * (odd8 p.2 : ZMod (2 ^ k)))
          ((2 : ZMod (2 ^ k)) ^ s * (odd8 q.1 : ZMod (2 ^ k)))
          ((2 : ZMod (2 ^ k)) ^ (s + (r - s)) * (odd8 q.2 : ZMod (2 ^ k))) := by
        simpa [famPair, hrs] using hiso
      exact invIPlus_preserved hs3 hd02 ht3 (odd8_mod2 p.1) (odd8_mod2 p.2)
        (odd8_mod2 q.1) (odd8_mod2 q.2) hiso'
    · rfl

/-- Kernel certificate: `invStd` separates all representatives for all 42 non-Hilbert types! -/
private lemma lower_bounds_std_cert :
    ∀ sb db tb : Fin 4,
      isAdmissible sb.val db.val tb.val = true →
      isHilbertType sb.val db.val tb.val = false →
      ((repsTable sb.val db.val tb.val).map (invStd sb.val db.val tb.val)).Nodup := by
  decide

/-! ### The 5 Hilbert-Symbol Lower Bounds via Elementary `isIso2` -/

private lemma not_isIso2_4_3_2 : ¬ isIso2 4 (by omega) 3 2 := by
  rintro ⟨x, ⟨i, hi⟩, hQ⟩
  -- Check mod 16: `3 x0^2 + 2 x1^2 - 6 x2^2 = 0` with `x` primitive
  have hsq : ∀ z : ZMod 16, (z ^ 2 = 0 ∨ z ^ 2 = 4) ∧ modPHom 2 4 (by omega) z = 0 ∨
      (z ^ 2 = 1 ∨ z ^ 2 = 9) ∧ modPHom 2 4 (by omega) z = 1 := by
    intro z; fin_cases z <;> decide
  have h0 := hsq (x 0)
  have h1 := hsq (x 1)
  have h2 := hsq (x 2)
  have hQ' : (3 : ZMod 16) * x 0 ^ 2 + 2 * x 1 ^ 2 - 3 * 2 * x 2 ^ 2 = 0 := hQ
  rcases h0 with ⟨h0s, h0m⟩ | ⟨h0s, h0m⟩ <;>
    rcases h1 with ⟨h1s, h1m⟩ | ⟨h1s, h1m⟩ <;>
    rcases h2 with ⟨h2s, h2m⟩ | ⟨h2s, h2m⟩
  · fin_cases i <;> simp [h0m, h1m, h2m] at hi
  all_goals
    rcases h0s with h0' | h0' <;> rcases h1s with h1' | h1' <;> rcases h2s with h2' | h2' <;>
    (rw [h0', h1', h2'] at hQ'; revert hQ'; decide)

private lemma not_isIso2_4_2_6 : ¬ isIso2 4 (by omega) 2 6 := by
  rintro ⟨x, ⟨i, hi⟩, hQ⟩
  have hsq : ∀ z : ZMod 16, (z ^ 2 = 0 ∨ z ^ 2 = 4) ∧ modPHom 2 4 (by omega) z = 0 ∨
      (z ^ 2 = 1 ∨ z ^ 2 = 9) ∧ modPHom 2 4 (by omega) z = 1 := by
    intro z; fin_cases z <;> decide
  have h0 := hsq (x 0)
  have h1 := hsq (x 1)
  have h2 := hsq (x 2)
  have hQ' : (2 : ZMod 16) * x 0 ^ 2 + 6 * x 1 ^ 2 - 2 * 6 * x 2 ^ 2 = 0 := hQ
  rcases h0 with ⟨h0s, h0m⟩ | ⟨h0s, h0m⟩ <;>
    rcases h1 with ⟨h1s, h1m⟩ | ⟨h1s, h1m⟩ <;>
    rcases h2 with ⟨h2s, h2m⟩ | ⟨h2s, h2m⟩
  · fin_cases i <;> simp [h0m, h1m, h2m] at hi
  all_goals
    rcases h0s with h0' | h0' <;> rcases h1s with h1' | h1' <;> rcases h2s with h2' | h2' <;>
    (rw [h0', h1', h2'] at hQ'; revert hQ'; decide)

/-- Helper: every `z : ZMod 64` has `z^2 ∈ {0, 4, 16, 36}` (even) or `z^2 ∈ {1, 9, 17, 25, 33, 41, 49, 57}` (odd),
and modulo 32 even squares are `{0, 4, 16}` while odd squares are `{1, 9, 17, 25}`!
For `Q(x) = 2 * a' x0^2 + 4 * b' x1^2 - 8 * c' x2^2 = 0 (mod 64)`, `x0` MUST be even (`x0 = 2 u`),
reducing directly to `a' u^2 + b' x1^2 - 2 c' x2^2 ≡ 0 (mod 16)` (and mod 8!). -/
private lemma even_of_mod64 {z : ZMod 64} (h : modPHom 2 6 (by omega) z = 0) :
    ∃ u : ZMod 64, z = 2 * u := by
  have hdvd : 2 ∣ z.val := by
    unfold modPHom at h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact h
  rcases hdvd with ⟨u, hu⟩
  refine ⟨(u : ZMod 64), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hu]; push_cast; rfl

private lemma sq_mod8_parity (n : ℕ) :
    (n % 2 = 0 → n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 4) ∧ (n % 2 = 1 → n ^ 2 % 8 = 1) := by
  have hlt : n % 8 < 8 := Nat.mod_lt _ (by decide)
  constructor
  · intro hp; rw [sq, Nat.mul_mod]; interval_cases h : (n % 8) <;> omega
  · intro hp; rw [sq, Nat.mul_mod]; interval_cases h : (n % 8) <;> omega

private lemma not_isIso2_6_2_12 : ¬ isIso2 6 (by omega) 2 12 := by
  rintro ⟨x, ⟨i, hi⟩, hQ⟩
  have hQ' : (2 : ZMod 64) * x 0 ^ 2 + 12 * x 1 ^ 2 - 2 * 12 * x 2 ^ 2 = 0 := hQ
  -- `x 0` must be even (`2 * x0^2 ≡ 0 mod 4`)
  have hx0_even : modPHom 2 6 (by omega) (x 0) = 0 := by
    by_contra hne
    have h4 : 4 ∣ (2 * (x 0).val ^ 2 + 12 * (x 1).val ^ 2 + 40 * (x 2).val ^ 2) := by
      have h64 : ((2 * (x 0).val ^ 2 + 12 * (x 1).val ^ 2 + 40 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
        have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
        have h40 : (40 : ZMod 64) = -(2 * 12 : ZMod 64) := by decide
        push_cast; rw [hcast, hcast, hcast, h40]; linear_combination hQ'
      exact dvd_trans (by decide : 4 ∣ 64) ((ZMod.natCast_eq_zero_iff _ 64).mp h64)
    have hodd0 : (x 0).val % 2 = 1 := by
      unfold modPHom at hne
      rw [← ZMod.natCast_zmod_val (x 0), map_natCast, ZMod.natCast_eq_zero_iff] at hne
      omega
    have hsq0 : ((x 0).val ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hodd0]
    omega
  obtain ⟨u, hu⟩ := even_of_mod64 hx0_even
  -- Now `8 u^2 + 12 x1^2 + 40 x2^2 ≡ 0 (mod 64)`, so `x1` must be even too (`12 x1^2 ≡ 0 mod 8`)!
  have hx1_even : modPHom 2 6 (by omega) (x 1) = 0 := by
    by_contra hne
    have h8 : 8 ∣ (8 * u.val ^ 2 + 12 * (x 1).val ^ 2 + 40 * (x 2).val ^ 2) := by
      have h64 : ((8 * u.val ^ 2 + 12 * (x 1).val ^ 2 + 40 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
        have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
        have h40 : (40 : ZMod 64) = -(2 * 12 : ZMod 64) := by decide
        push_cast; rw [hcast, hcast, hcast, h40]; rw [hu] at hQ'; linear_combination hQ'
      exact dvd_trans (by decide : 8 ∣ 64) ((ZMod.natCast_eq_zero_iff _ 64).mp h64)
    have hodd1 : (x 1).val % 2 = 1 := by
      unfold modPHom at hne
      rw [← ZMod.natCast_zmod_val (x 1), map_natCast, ZMod.natCast_eq_zero_iff] at hne
      omega
    have hsq1 : ((x 1).val ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hodd1]
    omega
  obtain ⟨v, hv⟩ := even_of_mod64 hx1_even
  -- Since `x 0` and `x 1` are even, `x 2` MUST be odd!
  have hx2_odd : (x 2).val % 2 = 1 := by
    have hne : modPHom 2 6 (by omega) (x 2) ≠ 0 := by
      fin_cases i
      · exact (hi hx0_even).elim
      · exact (hi hx1_even).elim
      · exact hi
    unfold modPHom at hne
    rw [← ZMod.natCast_zmod_val (x 2), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hne
    omega
  -- Now `8 u^2 + 48 v^2 + 40 x2^2 ≡ 0 (mod 64)` ⇒ `u^2 + 6 v^2 + 5 x2^2 ≡ 0 (mod 8)`!
  have h64 : 64 ∣ (8 * u.val ^ 2 + 48 * v.val ^ 2 + 40 * (x 2).val ^ 2) := by
    have : ((8 * u.val ^ 2 + 48 * v.val ^ 2 + 40 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
      have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
      have h40 : (40 : ZMod 64) = -(2 * 12 : ZMod 64) := by decide
      push_cast; rw [hcast, hcast, hcast, h40]; rw [hu, hv] at hQ'; linear_combination hQ'
    exact (ZMod.natCast_eq_zero_iff _ 64).mp this
  have hmod8 : (u.val ^ 2 + 6 * v.val ^ 2 + 5 * (x 2).val ^ 2) % 8 = 0 := by omega
  have hsq8 : ∀ n : ℕ, n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := fun n => by
    by_cases h : n % 2 = 0
    · rcases (sq_mod8_parity n).1 h with h0 | h4; exact Or.inl h0; exact Or.inr (Or.inr h4)
    · exact Or.inr (Or.inl ((sq_mod8_parity n).2 (by omega)))
  have hsq8_odd : ((x 2).val ^ 2) % 8 = 1 := (sq_mod8_parity (x 2).val).2 hx2_odd
  rcases hsq8 u.val with hu8 | hu8 | hu8 <;> rcases hsq8 v.val with hv8 | hv8 | hv8 <;> omega

private lemma not_isIso2_6_2_24 : ¬ isIso2 6 (by omega) 2 24 := by
  rintro ⟨x, ⟨i, hi⟩, hQ⟩
  have hQ' : (2 : ZMod 64) * x 0 ^ 2 + 24 * x 1 ^ 2 - 2 * 24 * x 2 ^ 2 = 0 := hQ
  have hx0_even : modPHom 2 6 (by omega) (x 0) = 0 := by
    by_contra hne
    have h4 : 4 ∣ (2 * (x 0).val ^ 2 + 24 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2) := by
      have h64 : ((2 * (x 0).val ^ 2 + 24 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
        have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
        have h16 : (16 : ZMod 64) = -(2 * 24 : ZMod 64) := by decide
        push_cast; rw [hcast, hcast, hcast, h16]; linear_combination hQ'
      exact dvd_trans (by decide : 4 ∣ 64) ((ZMod.natCast_eq_zero_iff _ 64).mp h64)
    have hodd0 : (x 0).val % 2 = 1 := by
      unfold modPHom at hne
      rw [← ZMod.natCast_zmod_val (x 0), map_natCast, ZMod.natCast_eq_zero_iff] at hne
      omega
    have hsq0 : ((x 0).val ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hodd0]
    omega
  obtain ⟨u, hu⟩ := even_of_mod64 hx0_even
  have h12_odd : (x 1).val % 2 = 1 ∨ (x 2).val % 2 = 1 := by
    have hne : modPHom 2 6 (by omega) (x 1) ≠ 0 ∨ modPHom 2 6 (by omega) (x 2) ≠ 0 := by
      fin_cases i
      · exact (hi hx0_even).elim
      · exact Or.inl hi
      · exact Or.inr hi
    rcases hne with h | h
    · left; unfold modPHom at h
      rw [← ZMod.natCast_zmod_val (x 1), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h; omega
    · right; unfold modPHom at h
      rw [← ZMod.natCast_zmod_val (x 2), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h; omega
  have h64 : 64 ∣ (8 * u.val ^ 2 + 24 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2) := by
    have : ((8 * u.val ^ 2 + 24 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
      have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
      have h16 : (16 : ZMod 64) = -(2 * 24 : ZMod 64) := by decide
      push_cast; rw [hcast, hcast, hcast, h16]; rw [hu] at hQ'; linear_combination hQ'
    exact (ZMod.natCast_eq_zero_iff _ 64).mp this
  have hmod8 : (u.val ^ 2 + 3 * (x 1).val ^ 2 + 2 * (x 2).val ^ 2) % 8 = 0 := by omega
  have hsq8 : ∀ n : ℕ, n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := fun n => by
    by_cases h : n % 2 = 0
    · rcases (sq_mod8_parity n).1 h with h0 | h4; exact Or.inl h0; exact Or.inr (Or.inr h4)
    · exact Or.inr (Or.inl ((sq_mod8_parity n).2 (by omega)))
  rcases h12_odd with h1o | h2o
  · have h1s := (sq_mod8_parity (x 1).val).2 h1o
    rcases hsq8 u.val with hu' | hu' | hu' <;> rcases hsq8 (x 2).val with h2' | h2' | h2' <;> omega
  · have h2s := (sq_mod8_parity (x 2).val).2 h2o
    rcases hsq8 u.val with hu' | hu' | hu' <;> rcases hsq8 (x 1).val with h1' | h1' | h1' <;> omega

private lemma not_isIso2_6_6_8 : ¬ isIso2 6 (by omega) 6 8 := by
  rintro ⟨x, ⟨i, hi⟩, hQ⟩
  have hQ' : (6 : ZMod 64) * x 0 ^ 2 + 8 * x 1 ^ 2 - 6 * 8 * x 2 ^ 2 = 0 := hQ
  have hx0_even : modPHom 2 6 (by omega) (x 0) = 0 := by
    by_contra hne
    have h4 : 4 ∣ (6 * (x 0).val ^ 2 + 8 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2) := by
      have h64 : ((6 * (x 0).val ^ 2 + 8 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
        have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
        have h16 : (16 : ZMod 64) = -(6 * 8 : ZMod 64) := by decide
        push_cast; rw [hcast, hcast, hcast, h16]; linear_combination hQ'
      exact dvd_trans (by decide : 4 ∣ 64) ((ZMod.natCast_eq_zero_iff _ 64).mp h64)
    have hodd0 : (x 0).val % 2 = 1 := by
      unfold modPHom at hne
      rw [← ZMod.natCast_zmod_val (x 0), map_natCast, ZMod.natCast_eq_zero_iff] at hne
      omega
    have hsq0 : ((x 0).val ^ 2) % 2 = 1 := by rw [sq, Nat.mul_mod, hodd0]
    omega
  obtain ⟨u, hu⟩ := even_of_mod64 hx0_even
  have h12_odd : (x 1).val % 2 = 1 ∨ (x 2).val % 2 = 1 := by
    have hne : modPHom 2 6 (by omega) (x 1) ≠ 0 ∨ modPHom 2 6 (by omega) (x 2) ≠ 0 := by
      fin_cases i
      · exact (hi hx0_even).elim
      · exact Or.inl hi
      · exact Or.inr hi
    rcases hne with h | h
    · left; unfold modPHom at h
      rw [← ZMod.natCast_zmod_val (x 1), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h; omega
    · right; unfold modPHom at h
      rw [← ZMod.natCast_zmod_val (x 2), map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h; omega
  have h64 : 64 ∣ (24 * u.val ^ 2 + 8 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2) := by
    have : ((24 * u.val ^ 2 + 8 * (x 1).val ^ 2 + 16 * (x 2).val ^ 2 : ℕ) : ZMod 64) = 0 := by
      have hcast : ∀ z : ZMod 64, ((z.val : ZMod 64)) = z := ZMod.natCast_zmod_val
      have h16 : (16 : ZMod 64) = -(6 * 8 : ZMod 64) := by decide
      push_cast; rw [hcast, hcast, hcast, h16]; rw [hu] at hQ'; linear_combination hQ'
    exact (ZMod.natCast_eq_zero_iff _ 64).mp this
  have hmod8 : (3 * u.val ^ 2 + (x 1).val ^ 2 + 2 * (x 2).val ^ 2) % 8 = 0 := by omega
  have hsq8 : ∀ n : ℕ, n ^ 2 % 8 = 0 ∨ n ^ 2 % 8 = 1 ∨ n ^ 2 % 8 = 4 := fun n => by
    by_cases h : n % 2 = 0
    · rcases (sq_mod8_parity n).1 h with h0 | h4; exact Or.inl h0; exact Or.inr (Or.inr h4)
    · exact Or.inr (Or.inl ((sq_mod8_parity n).2 (by omega)))
  rcases h12_odd with h1o | h2o
  · have h1s := (sq_mod8_parity (x 1).val).2 h1o
    rcases hsq8 u.val with hu' | hu' | hu' <;> rcases hsq8 (x 2).val with h2' | h2' | h2' <;> omega
  · have h2s := (sq_mod8_parity (x 2).val).2 h2o
    rcases hsq8 u.val with hu' | hu' | hu' <;> rcases hsq8 (x 1).val with h1' | h1' | h1' <;> omega

/-- Lower bound helper from a nodup list of pairwise non-isometric representatives in `family2`. -/
private lemma card_ge_of_reps {k s r : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hr : r ≤ k)
    (L : List (Fin 4 × Fin 4))
    (hsep : ∀ i j : Fin L.length, i ≠ j →
      ¬ Isometric (famPair k s r (odd8 (L.get i).1) (odd8 (L.get i).2)).1
          (famPair k s r (odd8 (L.get i).1) (odd8 (L.get i).2)).2
          (famPair k s r (odd8 (L.get j).1) (odd8 (L.get j).2)).1
          (famPair k s r (odd8 (L.get j).1) (odd8 (L.get j).2)).2) :
    L.length ≤ classCount2 k s r := by
  let _ := Classical.decEq (Quotient (isoSetoid2 k))
  let f : Fin L.length → Quotient (isoSetoid2 k) := fun i =>
    Quotient.mk (isoSetoid2 k) (famPair k s r (odd8 (L.get i).1) (odd8 (L.get i).2))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact hsep i j hne (Quotient.exact hij)
  have hsub : Finset.univ.image f ⊆ (family2 k s r).image (Quotient.mk (isoSetoid2 k)) := by
    intro c hc
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with ⟨i, rfl⟩
    exact ⟨famPair k s r (odd8 (L.get i).1) (odd8 (L.get i).2),
      famPair_mem_family2 hk hs hr (odd8_mod2 _) (odd8_mod2 _), rfl⟩
  calc L.length
      = (Finset.univ : Finset (Fin L.length)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((family2 k s r).image (Quotient.mk (isoSetoid2 k))).card := Finset.card_le_card hsub
    _ = classCount2 k s r := rfl

/-! ### Theorem 19 (`teo:R`): `N_k(s, r) = R(min s 3, min (r - s) 3, min (k - r) 3)` -/

theorem classCount2_eq_R_table {k s r : ℕ} (hk : 4 ≤ k) (hsr : s ≤ r) (hrk : r ≤ k) :
    classCount2 k s r = R_table (min s 3) (min (r - s) 3) (min (k - r) 3) := by
  apply le_antisymm (classCount2_le_R_table hk hsr hrk)
  set sb := min s 3
  set db := min (r - s) 3
  set tb := min (k - r) 3
  have hadm : isAdmissible sb db tb = true := by
    unfold isAdmissible
    simp only [sb, db, tb, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  by_cases hH : isHilbertType sb db tb = false
  · -- All 42 non-Hilbert types: separated by `invStd`!
    let L := repsTable sb db tb
    have hlen : L.length = R_table sb db tb :=
      repsTable_length_check ⟨sb, by omega⟩ ⟨db, by omega⟩ ⟨tb, by omega⟩
    rw [← hlen]
    apply card_ge_of_reps (by omega) (by omega) hrk L
    intro i j hne hiso
    have hnodup : (L.map (invStd sb db tb)).Nodup :=
      lower_bounds_std_cert ⟨sb, by omega⟩ ⟨db, by omega⟩ ⟨tb, by omega⟩ hadm hH
    have hinj := List.nodup_iff_injective_get.mp hnodup
    have heq := invStd_preserved hk hsr hrk hiso
    have hlen_map : (L.map (invStd sb db tb)).length = L.length := List.length_map _
    have hget := hinj (a₁ := ⟨i.val, by rw [hlen_map]; exact i.isLt⟩)
      (a₂ := ⟨j.val, by rw [hlen_map]; exact j.isLt⟩)
      (by simp only [List.get_eq_getElem, List.getElem_map]; exact heq)
    exact hne (Fin.ext (by simpa using congrArg Fin.val hget))
  · -- The 5 Hilbert-symbol types: reduce via `classCount2_eq_t3` to `k = r + 3`!
    have hHtrue : isHilbertType sb db tb = true := by cases h : isHilbertType sb db tb <;> simp_all
    have hrt : r + 3 ≤ k := by unfold isHilbertType at hHtrue; simp at hHtrue; omega
    rw [classCount2_eq_t3 hsr hrt]
    unfold isHilbertType at hHtrue
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hHtrue
    rcases hHtrue with ((((⟨⟨hs0, hd0⟩, ht3⟩ | ⟨⟨hs0, hd1⟩, ht3⟩) | ⟨⟨hs1, hd0⟩, ht3⟩) |
        ⟨⟨hs1, hd1⟩, ht3⟩) | ⟨⟨hs1, hd2⟩, ht3⟩)
    · -- `(0, 0, 3)` at `(k=3, s=0, r=0)`: `(1, 1)` vs `(3, 3)` over `ZMod 8`!
      have hs' : s = 0 := by omega
      have hr' : r = 0 := by omega
      subst hs'; subst hr'
      rw [hs0, hd0, ht3]
      change R_table 0 0 3 ≤ classCount2 3 0 0
      have hlen : ([(0, 0), (1, 1)] : List (Fin 4 × Fin 4)).length = R_table 0 0 3 := rfl
      rw [← hlen]
      apply card_ge_of_reps (by omega) (by omega) (by omega) [(0, 0), (1, 1)]
      intro i j hne hiso
      fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
      · exact not_isometric_eight_11_33 (by simpa [famPair, odd8] using hiso)
      · exact not_isometric_eight_11_33 (by simpa [famPair, odd8] using hiso.symm)
    · -- `(0, 1, 3)` at `(k=4, s=0, r=1)`: `(1, 2)` vs `(3, 2)` over `ZMod 16`!
      have hs' : s = 0 := by omega
      have hr' : r = 1 := by omega
      subst hs'; subst hr'
      rw [hs0, hd1, ht3]
      change R_table 0 1 3 ≤ classCount2 4 0 1
      have hlen : ([(0, 0), (1, 0)] : List (Fin 4 × Fin 4)).length = R_table 0 1 3 := rfl
      rw [← hlen]
      have hiso12 : isIso2 4 (by decide) 1 2 :=
        ⟨![0, 1, 1], ⟨1, by decide⟩, by decide⟩
      have hsep : ¬ Isometric (1 : ZMod 16) 2 3 2 := fun h =>
        not_isIso2_4_3_2 ((isIso2_preserved (by decide) h).mp hiso12)
      apply card_ge_of_reps (by omega) (by omega) (by omega) [(0, 0), (1, 0)]
      intro i j hne hiso
      fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
      · exact hsep (by simpa [famPair, odd8] using hiso)
      · exact hsep (by simpa [famPair, odd8] using hiso.symm)
    · -- `(1, 0, 3)` at `(k=4, s=1, r=1)`: `(2, 2)` vs `(2, 6)` over `ZMod 16`!
      have hs' : s = 1 := by omega
      have hr' : r = 1 := by omega
      subst hs'; subst hr'
      rw [hs1, hd0, ht3]
      change R_table 1 0 3 ≤ classCount2 4 1 1
      have hlen : ([(0, 0), (0, 1)] : List (Fin 4 × Fin 4)).length = R_table 1 0 3 := rfl
      rw [← hlen]
      have hiso22 : isIso2 4 (by decide) 2 2 :=
        ⟨![1, 1, 1], ⟨0, by decide⟩, by decide⟩
      have hsep : ¬ Isometric (2 : ZMod 16) 2 2 6 := fun h =>
        not_isIso2_4_2_6 ((isIso2_preserved (by decide) h).mp hiso22)
      apply card_ge_of_reps (by omega) (by omega) (by omega) [(0, 0), (0, 1)]
      intro i j hne hiso
      fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
      · exact hsep (by simpa [famPair, odd8, show (2 : ZMod 16) * 3 = 6 by decide] using hiso)
      · exact hsep (by simpa [famPair, odd8, show (2 : ZMod 16) * 3 = 6 by decide] using hiso.symm)
    · -- `(1, 1, 3)` at `(k=5, s=1, r=2)`: lift 1 step to `k=6`, `(2, 4)` vs `(2, 12)`!
      have hs' : s = 1 := by omega
      have hr' : r = 2 := by omega
      subst hs'; subst hr'
      rw [hs1, hd1, ht3]
      change R_table 1 1 3 ≤ classCount2 5 1 2
      have hlen : ([(0, 0), (0, 1)] : List (Fin 4 × Fin 4)).length = R_table 1 1 3 := rfl
      rw [← hlen]
      have hiso24 : isIso2 6 (by decide) 2 4 :=
        ⟨![2, 0, 1], ⟨2, by decide⟩, by decide⟩
      have hsep : ¬ Isometric (famPair 5 1 2 1 1).1 (famPair 5 1 2 1 1).2
          (famPair 5 1 2 1 3).1 (famPair 5 1 2 1 3).2 := fun h => by
        have h6 := lift_isometric_two_pow (k := 5) (s := 1) (r := 2) (by omega) (by omega) (by omega)
          (u := 1) (v := 1) (u' := 1) (v' := 3) rfl rfl rfl rfl h
        have h6' : Isometric (2 : ZMod 64) 4 2 12 := by
          simpa [show (2 : ZMod 64) ^ 2 = 4 by decide,
            show (4 : ZMod 64) * 3 = 12 by decide] using h6
        exact not_isIso2_6_2_12 ((isIso2_preserved (by decide) h6').mp hiso24)
      apply card_ge_of_reps (by omega) (by omega) (by omega) [(0, 0), (0, 1)]
      intro i j hne hiso
      fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
      · exact hsep (by simpa [odd8] using hiso)
      · exact hsep (by simpa [odd8] using hiso.symm)
    · -- `(1, 2, 3)` at `(k=6, s=1, r=3)`: `(2, 8), (2, 24), (6, 8), (6, 40)` via `I₁` + `isIso2`!
      have hs' : s = 1 := by omega
      have hr' : r = 3 := by omega
      subst hs'; subst hr'
      rw [hs1, hd2, ht3]
      change R_table 1 2 3 ≤ classCount2 6 1 3
      have hlen : ([(0, 0), (0, 1), (1, 0), (1, 2)] : List (Fin 4 × Fin 4)).length = R_table 1 2 3 := rfl
      rw [← hlen]
      have hiso_2_8 : isIso2 6 (by decide) 2 8 := ⟨![2, 1, 1], ⟨1, by decide⟩, by decide⟩
      have hiso_6_40 : isIso2 6 (by decide) 6 40 := ⟨![2, 1, 0], ⟨1, by decide⟩, by decide⟩
      have hI1_sep : ∀ p q : Fin 4 × Fin 4,
          invI1Mask 2 3 3 (odd8 p.1) (odd8 p.2) ≠ invI1Mask 2 3 3 (odd8 q.1) (odd8 q.2) →
          ¬ Isometric (famPair 6 1 3 (odd8 p.1) (odd8 p.2)).1
              (famPair 6 1 3 (odd8 p.1) (odd8 p.2)).2
              (famPair 6 1 3 (odd8 q.1) (odd8 q.2)).1
              (famPair 6 1 3 (odd8 q.1) (odd8 q.2)).2 := fun p q hneq hiso => by
        have h := congrArg Prod.fst (invStd_preserved (k := 6) (s := 1) (r := 3) (by omega) (by omega) (by omega) hiso)
        exact hneq (by simpa [invStd] using h)
      apply card_ge_of_reps (by omega) (by omega) (by omega) [(0, 0), (0, 1), (1, 0), (1, 2)]
      intro i j hne hiso
      fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
      · -- (0,0) vs (0,1): `(2, 8)` vs `(2, 24)`
        have h' : Isometric (2 : ZMod 64) 8 2 24 := by
          simpa [famPair, odd8, show (2 : ZMod 64) ^ 3 = 8 by decide,
            show (8 : ZMod 64) * 3 = 24 by decide] using hiso
        exact not_isIso2_6_2_24 ((isIso2_preserved (by decide) h').mp hiso_2_8)
      · exact hI1_sep (0, 0) (1, 0) (by decide) hiso
      · exact hI1_sep (0, 0) (1, 2) (by decide) hiso
      · -- (0,1) vs (0,0)
        have h' : Isometric (2 : ZMod 64) 8 2 24 := by
          simpa [famPair, odd8, show (2 : ZMod 64) ^ 3 = 8 by decide,
            show (8 : ZMod 64) * 3 = 24 by decide] using hiso.symm
        exact not_isIso2_6_2_24 ((isIso2_preserved (by decide) h').mp hiso_2_8)
      · exact hI1_sep (0, 1) (1, 0) (by decide) hiso
      · exact hI1_sep (0, 1) (1, 2) (by decide) hiso
      · exact hI1_sep (1, 0) (0, 0) (by decide) hiso
      · exact hI1_sep (1, 0) (0, 1) (by decide) hiso
      · -- (1,0) vs (1,2): `(6, 8)` vs `(6, 40)`
        have h' : Isometric (6 : ZMod 64) 40 6 8 := by
          simpa [famPair, odd8, show (2 : ZMod 64) * 3 = 6 by decide,
            show (2 : ZMod 64) ^ 3 = 8 by decide,
            show (8 : ZMod 64) * 5 = 40 by decide] using hiso.symm
        exact not_isIso2_6_6_8 ((isIso2_preserved (by decide) h').mp hiso_6_40)
      · exact hI1_sep (1, 2) (0, 0) (by decide) hiso
      · exact hI1_sep (1, 2) (0, 1) (by decide) hiso
      · -- (1,2) vs (1,0)
        have h' : Isometric (6 : ZMod 64) 40 6 8 := by
          simpa [famPair, odd8, show (2 : ZMod 64) * 3 = 6 by decide,
            show (2 : ZMod 64) ^ 3 = 8 by decide,
            show (8 : ZMod 64) * 5 = 40 by decide] using hiso
        exact not_isIso2_6_6_8 ((isIso2_preserved (by decide) h').mp hiso_6_40)

end QuaternionRingsZn

end
