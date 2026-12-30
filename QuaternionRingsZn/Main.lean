module

public import QuaternionRingsZn.TwoPowClassify
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Main Theorems: `Theorem 14` (`N(2^k)`) and `Theorem 1` (`N(n)`) of `arXiv:2612.46262`

We combine:
- `thm_multiplicative_proof` (`Lemma 2`, `Basic.lean`),
- `thm_odd_prime_pow_proof` (`[GMO18]`, `OddPrime.lean`),
- `N_one`, `N_two`, `N_four`, `N_eight` (`Basic.lean`, `SmallCases.lean`),
- `family_eq_of_isometric_two_pow`, `isometric_overlap` (`TwoPowSetup.lean`),
- `classCount2_eq_R_table` (`Theorem 19`, `TwoPowClassify.lean`),
to derive the exact formula for `N(2^k)` (Theorem 14) and for every positive integer `n`
(Theorem 1).
-/

@[expose] public section

namespace QuaternionRingsZn

/-! ### Summing Table 1 for `k ≥ 4` (`Theorem 14`) -/

/-- Row sum `∑_{s=0}^r R_table (min s 3) (min (r - s) 3) (min (k - r) 3)`. -/
def rowSumR (k r : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (r + 1), R_table (min s 3) (min (r - s) 3) (min (k - r) 3)

/-- Total Table-1 sum minus the unique overlap `F_k(k-1, k-1) = F_k(k-1, k)`. -/
def sumRTable (k : ℕ) : ℕ :=
  (∑ r ∈ Finset.range (k + 1), rowSumR k r) - 1

/-- For `k ≥ 4`, `N (2 ^ k) = sumRTable k`. -/
lemma N_two_pow_eq_sumRTable {k : ℕ} (hk : 4 ≤ k) : N (2 ^ k) = sumRTable k := by
  classical
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  let q := Quotient.mk (isoSetoid2 k)
  -- Step 1: `N (2 ^ k) = (Finset.univ.image q).card` via `thm_isometry_criterion_proof`
  have hN_eq : N (2 ^ k) = (Finset.univ.image q).card := by
    let e : Quotient (quatSetoid (2 ^ k)) ≃ Quotient (isoSetoid2 k) :=
      Quotient.congr (Equiv.refl _) fun p q' => by
        show (quatSetoid (2 ^ k)).r p q' ↔ Isometric p.1 p.2 q'.1 q'.2
        exact (thm_isometry_criterion_proof k (by omega) q'.1 q'.2 p.1 p.2).trans
          ⟨fun h => h.symm, fun h => h.symm⟩
    have hsurj : Finset.univ.image q = Finset.univ := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact Quotient.exists_rep c
    unfold N
    rw [Nat.card_congr e, hsurj, Nat.card_eq_fintype_card, Finset.card_univ]
  -- Step 2: Decompose `Finset.univ.image q` over `I.erase ⟨k - 1, k - 1⟩`
  let I : Finset (Σ _ : ℕ, ℕ) := (Finset.range (k + 1)).sigma fun r => Finset.range (r + 1)
  let drop : Σ _ : ℕ, ℕ := ⟨k - 1, k - 1⟩
  have hdrop_mem : drop ∈ I := by
    simp only [I, drop, Finset.mem_sigma, Finset.mem_range]; omega
  have htop_mem : (⟨k, k - 1⟩ : Σ _ : ℕ, ℕ) ∈ I.erase drop := by
    simp only [Finset.mem_erase, I, drop, Finset.mem_sigma, Finset.mem_range, ne_eq, Sigma.mk.inj_iff]
    refine ⟨?_, by omega, by omega⟩
    intro h; omega
  have hval_km1 : ∀ x : ZMod (2 ^ k), valP 2 k x = k - 1 → x = (2 : ZMod (2 ^ k)) ^ (k - 1) := by
    intro x hx
    obtain ⟨u, hu, heq⟩ := exists_pow_mul_unit Nat.prime_two (by omega) x
    rw [hx, Nat.cast_ofNat] at heq
    have hu_odd : u.val % 2 = 1 := by
      have hne := (isUnit_zmod_prime_pow_iff Nat.prime_two (by omega) u).mp hu
      unfold modPHom at hne
      rw [← ZMod.natCast_zmod_val u, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at hne
      omega
    have h2 : (2 : ZMod (2 ^ k)) ^ (k - 1) * u = (2 : ZMod (2 ^ k)) ^ (k - 1) := by
      have hsub : (2 : ZMod (2 ^ k)) ^ (k - 1) * (u - 1) = 0 := by
        have h2dvd : 2 ∣ (u - 1).val := by
          have hmod : modPHom 2 k (by omega) (u - 1) = 0 := by
            rw [map_sub, map_one]
            unfold modPHom
            rw [← ZMod.natCast_zmod_val u, map_natCast, zmod2_of_odd hu_odd, sub_self]
          unfold modPHom at hmod
          rw [← ZMod.natCast_zmod_val (u - 1), map_natCast, ZMod.natCast_eq_zero_iff] at hmod
          exact hmod
        rcases h2dvd with ⟨m, hm⟩
        have hcast : u - 1 = 2 * (m : ZMod (2 ^ k)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val (u - 1), hm]
          push_cast; rfl
        have h2k : (2 : ZMod (2 ^ k)) ^ k = 0 := by
          change ((2 : ℕ) : ZMod (2 ^ k)) ^ k = 0
          rw [← Nat.cast_pow]; exact ZMod.natCast_self (2 ^ k)
        rw [hcast, ← mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega, h2k, zero_mul]
      linear_combination hsub
    rw [heq, h2]
  have hunion : Finset.univ.image q =
      (I.erase drop).biUnion (fun x => (family2 k x.2 x.1).image q) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      -- Swap if needed so `valP a ≤ valP b`
      have hord : ∃ p : ZMod (2 ^ k) × ZMod (2 ^ k),
          Isometric a b p.1 p.2 ∧ valP 2 k p.1 ≤ valP 2 k p.2 := by
        by_cases hle : valP 2 k a ≤ valP 2 k b
        · exact ⟨(a, b), Isometric.refl _ _, hle⟩
        · exact ⟨(b, a), isometric_swap a b, by dsimp only; omega⟩
      rcases hord with ⟨p, hp_iso, hp_le⟩
      set s := valP 2 k p.1
      set r := valP 2 k p.2
      have hrk : r ≤ k := valP_le 2 k Nat.prime_two (by omega) p.2
      by_cases hsr_drop : (⟨r, s⟩ : Σ _ : ℕ, ℕ) = drop
      · have hs' : s = k - 1 := by simpa [drop] using congrArg Sigma.snd hsr_drop
        have hr' : r = k - 1 := by simpa [drop] using congrArg Sigma.fst hsr_drop
        have hp1 : p.1 = (2 : ZMod (2 ^ k)) ^ (k - 1) := hval_km1 p.1 hs'
        have hp2 : p.2 = (2 : ZMod (2 ^ k)) ^ (k - 1) := hval_km1 p.2 hr'
        refine ⟨⟨k, k - 1⟩, htop_mem, ((2 : ZMod (2 ^ k)) ^ (k - 1), 0), ?_, ?_⟩
        · simp only [family2, Finset.mem_filter, Finset.mem_univ, true_and, valP_zero]
          have hval1 : valP 2 k ((2 : ZMod (2 ^ k)) ^ (k - 1)) = k - 1 := by
            simpa [mul_one] using valP_pow_mul_unit Nat.prime_two (by omega) (k - 1) (by omega)
              (isUnit_one : IsUnit (1 : ZMod (2 ^ k)))
          exact ⟨hval1, trivial⟩
        · apply Quotient.sound
          change Isometric ((2 : ZMod (2 ^ k)) ^ (k - 1)) 0 a b
          have hov := isometric_overlap k (by omega)
          rw [hp1, hp2] at hp_iso
          exact hov.trans hp_iso.symm
      · refine ⟨⟨r, s⟩, Finset.mem_erase.mpr ⟨hsr_drop, ?_⟩, p, ?_, Quotient.sound hp_iso.symm⟩
        · simp only [I, Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [family2, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨rfl, rfl⟩
    · rintro ⟨_, _, p, _, rfl⟩
      exact ⟨p, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(I.erase drop) : Set (Σ _ : ℕ, ℕ))
      (fun x => (family2 k x.2 x.1).image q) := by
    intro x1 hx1 x2 hx2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [Finset.mem_image] at hc1 hc2
    rcases hc1 with ⟨p1, hp1, rfl⟩
    rcases hc2 with ⟨p2, hp2, heq⟩
    simp only [Finset.mem_coe, Finset.mem_erase, I, drop, Finset.mem_sigma, Finset.mem_range] at hx1 hx2
    simp only [family2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    have hiso : Isometric p1.1 p1.2 p2.1 p2.2 := (Quotient.exact heq).symm
    have hfam := family_eq_of_isometric_two_pow (by omega)
      (by rw [hp1.1, hp1.2]; omega) (by rw [hp2.1, hp2.2]; omega) hiso
    rw [hp1.1, hp1.2, hp2.1, hp2.2] at hfam
    rcases hfam with ⟨hs, hr⟩ | ⟨hs1, hs2, hr1, hr2⟩
    · exact hne (Sigma.ext hr (heq_of_eq hs))
    · have hr1_k : x1.1 = k := by
        by_contra h1
        have : x1.1 = k - 1 := by omega
        exact hx1.1 (Sigma.ext this (heq_of_eq hs1))
      have hr2_k : x2.1 = k := by
        by_contra h2
        have : x2.1 = k - 1 := by omega
        exact hx2.1 (Sigma.ext this (heq_of_eq hs2))
      exact hne (Sigma.ext (hr1_k.trans hr2_k.symm) (heq_of_eq (hs1.trans hs2.symm)))
  have hsum_erased :
      ∑ x ∈ I.erase drop, classCount2 k x.2 x.1 =
        (∑ x ∈ I, classCount2 k x.2 x.1) - classCount2 k (k - 1) (k - 1) := by
    have hadd := Finset.add_sum_erase I (fun x => classCount2 k x.2 x.1) hdrop_mem
    change classCount2 k (k - 1) (k - 1) + ∑ x ∈ I.erase drop, classCount2 k x.2 x.1 =
      ∑ x ∈ I, classCount2 k x.2 x.1 at hadd
    rw [← hadd, Nat.add_sub_cancel_left]
  have hdrop_count : classCount2 k (k - 1) (k - 1) = 1 := by
    rw [classCount2_eq_R_table hk (le_refl _) (by omega)]
    have h1 : min (k - 1) 3 = 3 := by omega
    have h2 : min (k - 1 - (k - 1)) 3 = 0 := by omega
    have h3 : min (k - (k - 1)) 3 = 1 := by omega
    rw [h1, h2, h3]; rfl
  rw [hN_eq, hunion, Finset.card_biUnion hdisj]
  have hcard_eq : ∀ x : Σ _ : ℕ, ℕ, ((family2 k x.2 x.1).image q).card = classCount2 k x.2 x.1 := by
    intro x; unfold classCount2; convert rfl
  simp_rw [hcard_eq]
  rw [hsum_erased, hdrop_count]
  unfold sumRTable rowSumR
  congr 1
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_range] at hr hs
  dsimp only
  exact classCount2_eq_R_table hk (by omega) (by omega)

/-- Closed formula for `rowSumR k r` whenever `5 ≤ r ≤ k`. -/
private lemma rowSumR_formula {k r : ℕ} (hr5 : 5 ≤ r) (_hrk : r ≤ k) :
    rowSumR k r =
      if k - r ≥ 3 then 16 * r - 36
      else if k - r = 2 then 8 * r - 11
      else 4 * r - 4 := by
  unfold rowSumR
  set tb := min (k - r) 3
  -- Split `range (r + 1)` into `0, 1, 2`, middle `3 ≤ s ≤ r - 3`, and `r - 2, r - 1, r`
  have hsplit1 : Finset.range (r + 1) = Finset.range (r - 2) ∪ {r - 2, r - 1, r} := by
    ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.range (r - 2)) ({r - 2, r - 1, r} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range] at hs1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs2
    omega
  have hsplit2 : Finset.range (r - 2) = Finset.range 3 ∪ Finset.Ico 3 (r - 2) := by
    ext s; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.range 3) (Finset.Ico 3 (r - 2)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_range] at hs1
    simp only [Finset.mem_Ico] at hs2
    omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hlow : ∑ s ∈ Finset.range 3, R_table (min s 3) (min (r - s) 3) tb =
      R_table 0 3 tb + R_table 1 3 tb + R_table 2 3 tb := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : min (r - 0) 3 = 3 := by omega
    have h1 : min (r - 1) 3 = 3 := by omega
    have h2 : min (r - 2) 3 = 3 := by omega
    simp only [h0, h1, h2]
    rfl
  have hmid : ∑ s ∈ Finset.Ico 3 (r - 2), R_table (min s 3) (min (r - s) 3) tb =
      (r - 5) * R_table 3 3 tb := by
    have hconst : ∀ s ∈ Finset.Ico 3 (r - 2),
        R_table (min s 3) (min (r - s) 3) tb = R_table 3 3 tb := by
      intro s hs
      simp only [Finset.mem_Ico] at hs
      rw [show min s 3 = 3 by omega, show min (r - s) 3 = 3 by omega]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      show r - 2 - 3 = r - 5 by omega]
  have hhigh : ∑ s ∈ ({r - 2, r - 1, r} : Finset ℕ), R_table (min s 3) (min (r - s) 3) tb =
      R_table 3 2 tb + R_table 3 1 tb + R_table 3 0 tb := by
    have hne1 : r - 2 ∉ ({r - 1, r} : Finset ℕ) := by simp; omega
    have hne2 : r - 1 ∉ ({r} : Finset ℕ) := by simp; omega
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    rw [show min (r - 2) 3 = 3 by omega, show min (r - (r - 2)) 3 = 2 by omega,
        show min (r - 1) 3 = 3 by omega, show min (r - (r - 1)) 3 = 1 by omega,
        show min r 3 = 3 by omega, show min (r - r) 3 = 0 by omega]
    omega
  rw [hlow, hmid, hhigh]
  by_cases h3 : k - r ≥ 3
  · have htb : tb = 3 := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h3), htb]
    change 6 + 8 + 8 + (r - 5) * 16 + (8 + 8 + 6) = 16 * r - 36
    omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
    by_cases h2 : k - r = 2
    · have htb : tb = 2 := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h2), htb]
      change 6 + 4 + 8 + (r - 5) * 8 + (4 + 4 + 3) = 8 * r - 11
      omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have h01 : tb = 0 ∨ tb = 1 := by omega
      rcases h01 with htb | htb <;> rw [htb]
      · change 4 + 4 + 4 + (r - 5) * 4 + (2 + 1 + 1) = 4 * r - 4; omega
      · change 4 + 4 + 4 + (r - 5) * 4 + (2 + 1 + 1) = 4 * r - 4; omega

/-- Recurrence `sumRTable (k + 1) = sumRTable k + 16 * k - 52` for all `k ≥ 7`. -/
private lemma sumRTable_succ {k : ℕ} (hk : 7 ≤ k) :
    sumRTable (k + 1) = sumRTable k + 16 * k - 52 := by
  unfold sumRTable
  -- Split `range (k + 1)` into `range (k - 2)` and `{k - 2, k - 1, k}`
  -- Split `range (k + 2)` into `range (k - 2)` and `{k - 2, k - 1, k, k + 1}`
  have h1 : ∑ r ∈ Finset.range (k + 1), rowSumR k r =
      (∑ r ∈ Finset.range (k - 2), rowSumR k r) +
        rowSumR k (k - 2) + rowSumR k (k - 1) + rowSumR k k := by
    rw [show k + 1 = (k - 2) + 1 + 1 + 1 by omega]
    simp only [Finset.sum_range_succ]
    have e1 : k - 2 + 1 = k - 1 := by omega
    have e2 : k - 2 + 1 + 1 = k := by omega
    rw [e1, e2]
  have h2 : ∑ r ∈ Finset.range (k + 2), rowSumR (k + 1) r =
      (∑ r ∈ Finset.range (k - 2), rowSumR (k + 1) r) +
        rowSumR (k + 1) (k - 2) + rowSumR (k + 1) (k - 1) +
        rowSumR (k + 1) k + rowSumR (k + 1) (k + 1) := by
    rw [show k + 2 = (k - 2) + 1 + 1 + 1 + 1 by omega]
    simp only [Finset.sum_range_succ]
    have e1 : k - 2 + 1 = k - 1 := by omega
    have e2 : k - 2 + 1 + 1 = k := by omega
    have e3 : k - 2 + 1 + 1 + 1 = k + 1 := by omega
    rw [e1, e2, e3]
  have hsame : ∑ r ∈ Finset.range (k - 2), rowSumR (k + 1) r =
      ∑ r ∈ Finset.range (k - 2), rowSumR k r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    unfold rowSumR
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [show min (k + 1 - r) 3 = 3 by omega, show min (k - r) 3 = 3 by omega]
  have r1 := rowSumR_formula (k := k) (r := k - 2) (by omega) (by omega)
  have r2 := rowSumR_formula (k := k) (r := k - 1) (by omega) (by omega)
  have r3 := rowSumR_formula (k := k) (r := k) (by omega) (by omega)
  have s1 := rowSumR_formula (k := k + 1) (r := k - 2) (by omega) (by omega)
  have s2 := rowSumR_formula (k := k + 1) (r := k - 1) (by omega) (by omega)
  have s3 := rowSumR_formula (k := k + 1) (r := k) (by omega) (by omega)
  have s4 := rowSumR_formula (k := k + 1) (r := k + 1) (by omega) (by omega)
  have hr1 : rowSumR k (k - 2) = 8 * (k - 2) - 11 := by
    rw [r1]; simp [show k - (k - 2) = 2 by omega]
  have hr2 : rowSumR k (k - 1) = 4 * (k - 1) - 4 := by
    rw [r2]; simp [show ¬ (k - (k - 1) ≥ 3) by omega, show ¬ (k - (k - 1) = 2) by omega]
  have hr3 : rowSumR k k = 4 * k - 4 := by
    rw [r3]; simp
  have hs1 : rowSumR (k + 1) (k - 2) = 16 * (k - 2) - 36 := by
    rw [s1]; simp [show k + 1 - (k - 2) ≥ 3 by omega]
  have hs2 : rowSumR (k + 1) (k - 1) = 8 * (k - 1) - 11 := by
    rw [s2]; simp [show k + 1 - (k - 1) = 2 by omega]
  have hs3 : rowSumR (k + 1) k = 4 * k - 4 := by
    rw [s3]; simp
  have hs4 : rowSumR (k + 1) (k + 1) = 4 * (k + 1) - 4 := by
    rw [s4]; simp
  rw [h1, h2, hsame, hr1, hr2, hr3, hs1, hs2, hs3, hs4]
  omega

private lemma sumRTable_base :
    sumRTable 4 = 32 ∧ sumRTable 5 = 56 ∧ sumRTable 6 = 90 ∧ sumRTable 7 = 138 := by
  decide

private lemma sumRTable_closed {k : ℕ} (hk : 7 ≤ k) :
    sumRTable k = 8 * k ^ 2 + 166 - 60 * k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h7 : k + 1 = 7
    · rw [h7]; exact sumRTable_base.2.2.2
    · have hk7 : 7 ≤ k := by omega
      rw [sumRTable_succ hk7, ih hk7]
      have hge : 60 * k ≤ 8 * k ^ 2 + 166 := by nlinarith
      have hge2 : 60 * (k + 1) ≤ 8 * (k + 1) ^ 2 + 166 := by nlinarith
      zify [hge, hge2]
      have hge3 : 52 ≤ 8 * k ^ 2 + 166 - 60 * k + 16 * k := by nlinarith
      zify [hge3, hge]
      ring

/-- **Theorem 14 / Theorem C + Remark 3 + Proposition 13 (`arXiv:2612.46262`)**. -/
theorem thm_two_pow_proof :
    N 1 = 1 ∧ N 2 = 1 ∧ N 4 = 7 ∧ N 8 = 16 ∧ N 16 = 32 ∧ N 32 = 56 ∧ N 64 = 90 ∧ N 128 = 138 ∧
    (∀ k : ℕ, 7 ≤ k → N (2 ^ k) = 8 * k ^ 2 + 166 - 60 * k) ∧
    (∀ k : ℕ, 7 ≤ k → N (2 ^ (k + 1)) = N (2 ^ k) + 16 * k - 52) := by
  refine ⟨N_one, N_two, N_four, N_eight, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change N (2 ^ 4) = 32; rw [N_two_pow_eq_sumRTable (by omega)]; exact sumRTable_base.1
  · change N (2 ^ 5) = 56; rw [N_two_pow_eq_sumRTable (by omega)]; exact sumRTable_base.2.1
  · change N (2 ^ 6) = 90; rw [N_two_pow_eq_sumRTable (by omega)]; exact sumRTable_base.2.2.1
  · change N (2 ^ 7) = 138; rw [N_two_pow_eq_sumRTable (by omega)]; exact sumRTable_base.2.2.2
  · intro k hk
    rw [N_two_pow_eq_sumRTable (by omega), sumRTable_closed hk]
  · intro k hk
    rw [N_two_pow_eq_sumRTable (by omega), N_two_pow_eq_sumRTable (by omega), sumRTable_succ hk]

/-! ### Theorem 1 / Main Theorem (`arXiv:2612.46262`) -/

/-- Exact value of `N (2 ^ k)` as a function of `k`. -/
def N2_formula (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | 3 => 16
  | 4 => 32
  | 5 => 56
  | 6 => 90
  | k => 8 * k ^ 2 + 166 - 60 * k

lemma N_two_pow_eq_formula (k : ℕ) : N (2 ^ k) = N2_formula k := by
  have h := thm_two_pow_proof
  match k with
  | 0 => simpa [N2_formula] using h.1
  | 1 => simpa [N2_formula] using h.2.1
  | 2 => simpa [N2_formula] using h.2.2.1
  | 3 => simpa [N2_formula] using h.2.2.2.1
  | 4 => simpa [N2_formula] using h.2.2.2.2.1
  | 5 => simpa [N2_formula] using h.2.2.2.2.2.1
  | 6 => simpa [N2_formula] using h.2.2.2.2.2.2.1
  | k + 7 => exact h.2.2.2.2.2.2.2.2.1 (k + 7) (by omega)

/-- **Theorem 1 / Main Theorem (`arXiv:2612.46262`)**: For every positive integer `n ≥ 1`,
`N(n) = N(2^{v_2(n)}) * ∏_{p | n, p odd} (2 * v_p(n)^2 + 2)`. -/
theorem thm_main_proof (n : ℕ) (hn : 1 ≤ n) :
    N n = N2_formula (n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (2 * (n.factorization p) ^ 2 + 2) := by
  have hn0 : n ≠ 0 := by omega
  -- Factor `n = 2 ^ (n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p)`
  have hfac : n = 2 ^ (n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p) := by
    have hprod : (n.factorization.prod fun p e => p ^ e) = n :=
      Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    by_cases h2 : 2 ∈ n.primeFactors
    · conv_lhs => rw [← hprod, ← Finset.mul_prod_erase _ _ h2]
    · have h2e : n.factorization 2 = 0 := by
        rw [Nat.mem_primeFactors] at h2
        by_contra hne
        exact h2 ⟨Nat.prime_two, Nat.dvd_of_factorization_pos hne, hn0⟩
      rw [h2e, pow_zero, one_mul, Finset.erase_eq_of_notMem h2, hprod]
  -- Coprimality of `2 ^ (n.factorization 2)` and the odd part
  have hcop2 : Nat.Coprime (2 ^ (n.factorization 2))
      (∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p)) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    simp only [Finset.mem_erase, Nat.mem_primeFactors] at hp
    exact ((Nat.coprime_primes Nat.prime_two hp.2.1).mpr (Ne.symm hp.1)).pow _ _
  have hodd_pos : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p) := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    simp only [Finset.mem_erase, Nat.mem_primeFactors] at hp
    exact pow_ne_zero _ hp.2.1.ne_zero
  -- Multiplicativity on the odd prime-power product by induction on `S ⊆ n.primeFactors.erase 2`
  have hodd_prod : ∀ S : Finset ℕ, S ⊆ n.primeFactors.erase 2 →
      N (∏ p ∈ S, p ^ (n.factorization p)) =
        ∏ p ∈ S, (2 * (n.factorization p) ^ 2 + 2) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _; simp [N_one]
    | @insert p s hp_not ih =>
      intro hsub
      have hp_mem : p ∈ n.primeFactors.erase 2 := hsub (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ n.primeFactors.erase 2 :=
        Finset.Subset.trans (Finset.subset_insert p s) hsub
      simp only [Finset.mem_erase, Nat.mem_primeFactors] at hp_mem
      have hp_prime : Nat.Prime p := hp_mem.2.1
      have hp_ne2 : p ≠ 2 := hp_mem.1
      have hp_pos : 1 ≤ n.factorization p := by
        have hpos : 0 < n.factorization p :=
          hp_prime.factorization_pos_of_dvd hn0 hp_mem.2.2.1
        omega
      have hcop_ps : Nat.Coprime (p ^ (n.factorization p)) (∏ q ∈ s, q ^ (n.factorization q)) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_mem : q ∈ n.primeFactors.erase 2 := hs_sub hq
        simp only [Finset.mem_erase, Nat.mem_primeFactors] at hq_mem
        have hpq : p ≠ q := fun h => hp_not (h ▸ hq)
        exact ((Nat.coprime_primes hp_prime hq_mem.2.1).mpr hpq).pow _ _
      have hs_pos : 1 ≤ ∏ q ∈ s, q ^ (n.factorization q) := by
        refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q hq => ?_)
        have hq_mem : q ∈ n.primeFactors.erase 2 := hs_sub hq
        simp only [Finset.mem_erase, Nat.mem_primeFactors] at hq_mem
        exact pow_ne_zero _ hq_mem.2.1.ne_zero
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not,
        thm_multiplicative_proof _ _ (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp_prime.ne_zero))
          hs_pos hcop_ps,
        thm_odd_prime_pow_proof p (n.factorization p) hp_prime hp_ne2 hp_pos,
        ih hs_sub]
  conv_lhs => rw [hfac]
  rw [thm_multiplicative_proof _ _ Nat.one_le_two_pow hodd_pos hcop2,
    N_two_pow_eq_formula, hodd_prod _ (Finset.Subset.refl _)]

end QuaternionRingsZn

end
