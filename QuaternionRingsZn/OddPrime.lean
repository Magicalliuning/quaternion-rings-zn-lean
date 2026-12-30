module

public import QuaternionRingsZn.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace QuaternionRingsZn

/-!
# Odd prime power classification: `N(p ^ e) = 2 * e ^ 2 + 2`

Self-contained proof of `[GMO18]` (Grau–Miguel–Oller-Marcén, 2018) over `ZMod (p ^ e)` for every
odd prime `p` and `e ≥ 1`, using Hensel lifting, elementary binary quadratic form reduction, and
kernel-cardinality / quadratic-character invariants.
-/

/-! ### `p`-adic valuation and divisibility helpers in `ZMod (p ^ e)` -/

/-- The `p`-adic valuation in `ZMod (p ^ e)`, truncated at `e` (`valP p e 0 = e`). -/
def valP (p e : ℕ) (x : ZMod (p ^ e)) : ℕ :=
  if x = 0 then e else padicValNat p x.val

lemma valP_zero (p e : ℕ) : valP p e 0 = e := by simp [valP]

lemma valP_le (p e : ℕ) (hp : Nat.Prime p) (_he : 1 ≤ e) (x : ZMod (p ^ e)) :
    valP p e x ≤ e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold valP
  split_ifs with hx
  · exact le_rfl
  · have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    have hxlt : x.val < p ^ e := ZMod.val_lt x
    by_contra hgt
    push Not at hgt
    have hdvd : p ^ e ∣ x.val := by
      have h1 : p ^ padicValNat p x.val ∣ x.val := pow_padicValNat_dvd
      exact dvd_trans (Nat.pow_dvd_pow p (by omega)) h1
    have hle := Nat.le_of_dvd hxpos hdvd
    omega

lemma valP_lt_of_ne_zero {p e : ℕ} (hp : Nat.Prime p) (_he : 1 ≤ e) {x : ZMod (p ^ e)}
    (hx : x ≠ 0) : valP p e x < e := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold valP
  rw [ite_eq_right hx]
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have hxlt : x.val < p ^ e := ZMod.val_lt x
  by_contra hge
  push Not at hge
  have hdvd : p ^ e ∣ x.val := dvd_trans (Nat.pow_dvd_pow p hge) pow_padicValNat_dvd
  have hle := Nat.le_of_dvd hxpos hdvd
  omega

lemma valP_eq_e_iff {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (x : ZMod (p ^ e)) :
    valP p e x = e ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have := valP_lt_of_ne_zero hp he hx
    omega
  · intro h; rw [h, valP_zero]

lemma pow_dvd_val_iff_le_valP {p e : ℕ} (hp : Nat.Prime p) (_he : 1 ≤ e)
    (m : ℕ) (hm : m ≤ e) (x : ZMod (p ^ e)) :
    p ^ m ∣ x.val ↔ m ≤ valP p e x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx; simp [valP, hm]
  · have hx0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
    unfold valP
    rw [ite_eq_right hx]
    exact padicValNat_dvd_iff_le hx0

lemma pow_mul_eq_zero_iff {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (m : ℕ) (hm : m ≤ e) (x : ZMod (p ^ e)) :
    (p : ZMod (p ^ e)) ^ (e - m) * x = 0 ↔ m ≤ valP p e x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hcast : ((p ^ (e - m) * x.val : ℕ) : ZMod (p ^ e)) = (p : ZMod (p ^ e)) ^ (e - m) * x := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.natCast_eq_zero_iff, ← pow_dvd_val_iff_le_valP hp he m hm]
  have hpe : p ^ e = p ^ (e - m) * p ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  conv_lhs => arg 1; rw [hpe]
  rw [Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]

lemma exists_pow_mul_unit {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (x : ZMod (p ^ e)) :
    ∃ u : ZMod (p ^ e), IsUnit u ∧ x = (p : ZMod (p ^ e)) ^ (valP p e x) * u := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hx : x = 0
  · subst hx
    refine ⟨1, isUnit_one, ?_⟩
    rw [valP_zero, mul_one, ← Nat.cast_pow]
    exact (ZMod.natCast_self (p ^ e)).symm
  · have hx0 : x.val ≠ 0 := fun h => hx ((ZMod.val_eq_zero x).mp h)
    have hv : valP p e x = padicValNat p x.val := by unfold valP; exact ite_eq_right hx
    have hdvd : p ^ padicValNat p x.val ∣ x.val := pow_padicValNat_dvd
    rcases hdvd with ⟨q, hq⟩
    have hq_not_dvd : ¬ p ∣ q := by
      intro hpq
      rcases hpq with ⟨r, rfl⟩
      have h1 : p ^ (padicValNat p x.val + 1) ∣ x.val :=
        ⟨r, by calc x.val = p ^ padicValNat p x.val * (p * r) := hq
          _ = p ^ (padicValNat p x.val + 1) * r := by rw [pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le hx0).mp h1
      omega
    refine ⟨(q : ZMod (p ^ e)), ?_, ?_⟩
    · rw [isUnit_zmod_prime_pow_iff hp he]
      unfold modPHom
      rw [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
      exact hq_not_dvd
    · rw [hv]
      have h1 : ((p ^ padicValNat p x.val * q : ℕ) : ZMod (p ^ e)) = x := by
        rw [← hq, ZMod.natCast_zmod_val]
      simpa using h1.symm

lemma valP_pow_mul_unit {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (s : ℕ) (hs : s ≤ e) {u : ZMod (p ^ e)} (hu : IsUnit u) :
    valP p e ((p : ZMod (p ^ e)) ^ s * u) = s := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hse : s = e
  · rw [hse]
    have h0 : (p : ZMod (p ^ e)) ^ e = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ e)
    rw [h0, zero_mul, valP_zero]
  · have hslt : s < e := by omega
    have hle : s ≤ valP p e ((p : ZMod (p ^ e)) ^ s * u) := by
      rw [← pow_mul_eq_zero_iff hp he s hs]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
      have h0 : (p : ZMod (p ^ e)) ^ e = 0 := by rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ e)
      rw [h0, zero_mul]
    have hnot : ¬ (s + 1 ≤ valP p e ((p : ZMod (p ^ e)) ^ s * u)) := by
      rw [← pow_mul_eq_zero_iff hp he (s + 1) (by omega)]
      intro hzero
      have hpe : (p : ZMod (p ^ e)) ^ (e - (s + 1)) * (p : ZMod (p ^ e)) ^ s =
          (p : ZMod (p ^ e)) ^ (e - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [← mul_assoc, hpe] at hzero
      have hp1 : (p : ZMod (p ^ e)) ^ (e - 1) = 0 := hu.mul_left_eq_zero.mp hzero
      have hcast : ((p ^ (e - 1) : ℕ) : ZMod (p ^ e)) = 0 := by simpa using hp1
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hle' := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have hlt' : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    omega

lemma valP_mul {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (x y : ZMod (p ^ e)) :
    valP p e (x * y) = min (valP p e x + valP p e y) e := by
  obtain ⟨u, hu, hx⟩ := exists_pow_mul_unit hp he x
  obtain ⟨v, hv, hy⟩ := exists_pow_mul_unit hp he y
  have h1 : x * y = (p : ZMod (p ^ e)) ^ (valP p e x + valP p e y) * (u * v) := by
    conv_lhs => rw [hx, hy]
    rw [pow_add]; ring
  rw [h1]
  have huv : IsUnit (u * v) := hu.mul hv
  by_cases hlt : valP p e x + valP p e y ≤ e
  · rw [min_eq_left hlt, valP_pow_mul_unit hp he _ hlt huv]
  · rw [min_eq_right (by omega)]
    have h0 : (p : ZMod (p ^ e)) ^ (valP p e x + valP p e y) = 0 := by
      rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
    rw [h0, zero_mul, valP_zero]

/-! ### Quadratic residues & Hensel lifting for odd prime `p` -/

lemma two_isUnit_odd_prime_pow {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    IsUnit (2 : ZMod (p ^ e)) := by
  rw [isUnit_zmod_prime_pow_iff hp he]
  unfold modPHom
  rw [map_ofNat]
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hge := hp.two_le
  omega

lemma exists_nonsquare_zmod_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∃ η : ZMod p, η ≠ 0 ∧ ¬ IsSquare η := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hp.two_le
    omega
  -- Every nonzero element x has (-x)^2 = x^2 with -x ≠ x, so |S| < p
  have hcard : S.card < Fintype.card (ZMod p) := by
    have hsub : S.card ≤ (Fintype.card (ZMod p) - 1) / 2 + 1 := by
      -- Partition nonzero elements into pairs {x, -x}; simpler: count fibers of sq on univ.erase 0
      let nz : Finset (ZMod p) := Finset.univ.erase 0
      let Snz : Finset (ZMod p) := nz.image (fun x : ZMod p => x ^ 2)
      have hS_sub : S ⊆ insert 0 Snz := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
        by_cases hx : x = 0
        · subst hx; simp
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
      have h2le : 2 * Snz.card ≤ nz.card := by
        have hfib : nz.card = ∑ y ∈ Snz, (nz.filter (fun x => x ^ 2 = y)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Snz, Finset.mem_image]
            constructor
            · intro hx; exact ⟨x ^ 2, ⟨x, hx, rfl⟩, hx, rfl⟩
            · rintro ⟨_, _, hx, _⟩; exact hx
          · intro y1 _ y2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter] at hx1 hx2
            exact hne (hx1.2.symm.trans hx2.2)
        rw [hfib]
        have hge2 : ∀ y ∈ Snz, 2 ≤ (nz.filter (fun x => x ^ 2 = y)).card := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have hnx_ne : -x ≠ x := by
            intro h
            have : (2 : ZMod p) * x = 0 := by linear_combination -h
            exact (mul_eq_zero.mp this).elim h2ne hx0
          have hsub2 : ({x, -x} : Finset (ZMod p)) ⊆ nz.filter (fun z => z ^ 2 = x ^ 2) := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · simp [Finset.mem_filter, hx]
            · simp [Finset.mem_filter, nz, neg_ne_zero.mpr hx0]
          have hc2 : ({x, -x} : Finset (ZMod p)).card = 2 := Finset.card_pair hnx_ne.symm
          calc 2 = ({x, -x} : Finset (ZMod p)).card := hc2.symm
            _ ≤ (nz.filter (fun z => z ^ 2 = x ^ 2)).card := Finset.card_le_card hsub2
        calc 2 * Snz.card = ∑ _y ∈ Snz, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ y ∈ Snz, (nz.filter (fun x => x ^ 2 = y)).card := Finset.sum_le_sum hge2
      have hnz_card : nz.card = Fintype.card (ZMod p) - 1 := by
        simp [nz, Finset.card_erase_of_mem]
      have h1 : S.card ≤ Snz.card + 1 := (Finset.card_le_card hS_sub).trans (Finset.card_insert_le _ _)
      omega
    have hcardp : Fintype.card (ZMod p) = p := ZMod.card p
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    omega
  have hne : S ≠ Finset.univ := fun h => by rw [h, Finset.card_univ] at hcard; exact lt_irrefl _ hcard
  have hss : ∃ η : ZMod p, η ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨η, hη⟩ := hss
  refine ⟨η, ?_, ?_⟩
  · intro h0; subst h0
    exact hη (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩)
  · rintro ⟨r, hr⟩
    exact hη (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by rw [sq, hr]⟩)

lemma exists_rep_one_binary_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0) :
    ∃ x y : ZMod p, u * x ^ 2 + v * y ^ 2 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let S : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p => x ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hp.two_le
    omega
  have hScard : (p + 1) / 2 ≤ S.card := by
    -- Each fiber of x ↦ x^2 has size ≤ 2, and fiber of 0 has size 1, so p = 1 + ∑_{y ≠ 0} |fib| ≤ 1 + 2*(|S|-1)
    have hsum : Fintype.card (ZMod p) = ∑ y ∈ S, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card := by
      rw [← Finset.card_univ, ← Finset.card_biUnion]
      · congr 1; ext x; simp [S]
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
    have h0mem : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    rw [← Finset.add_sum_erase _ _ h0mem] at hsum
    have hfib0 : (Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0)).card = 1 := by
      have : Finset.univ.filter (fun x : ZMod p => x ^ 2 = 0) = {0} := by
        ext x; simp
      rw [this, Finset.card_singleton]
    have hfib_le : ∀ y ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card ≤ 2 := by
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hy) with ⟨a, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : ZMod p => x ^ 2 = a ^ 2) ⊆ {a, -a} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hmul : (x - a) * (x + a) = 0 := by linear_combination hx
        rcases mul_eq_zero.mp hmul with h1 | h2
        · simp [sub_eq_zero.mp h1]
        · simp [eq_neg_of_add_eq_zero_left h2]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hle_sum : ∑ y ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card ≤
        2 * (S.erase 0).card := by
      calc ∑ y ∈ S.erase 0, (Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card
          ≤ ∑ _y ∈ S.erase 0, 2 := Finset.sum_le_sum hfib_le
        _ = 2 * (S.erase 0).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [ZMod.card, hfib0] at hsum
    have herase : (S.erase 0).card = S.card - 1 := Finset.card_erase_of_mem h0mem
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0mem⟩
    omega
  let A : Finset (ZMod p) := S.image (fun t => u * t)
  let B : Finset (ZMod p) := S.image (fun t => 1 - v * t)
  have hA : A.card = S.card :=
    Finset.card_image_of_injective S (fun x y h => mul_left_cancel₀ hu h)
  have hB : B.card = S.card :=
    Finset.card_image_of_injective S (fun x y h => mul_left_cancel₀ hv (by linear_combination -h))
  have hnot_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle : (A ∪ B).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hA, hB, ZMod.card] at hle
    have hp_odd : p % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one p
      rcases this with h0 | h1
      · exfalso; have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp2 ((hp.dvd_iff_eq (by decide)).mp hdvd)
      · exact h1
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨z, hzA, hzB⟩ := hnot_disj
  rcases Finset.mem_image.mp hzA with ⟨t1, ht1, rfl⟩
  rcases Finset.mem_image.mp ht1 with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hzB with ⟨t2, ht2, hEq⟩
  rcases Finset.mem_image.mp ht2 with ⟨y, _, rfl⟩
  exact ⟨x, y, by linear_combination -hEq⟩

/-- Hensel lifting of a square root of a unit in `ZMod (p ^ e)` for odd prime `p`. -/
lemma hensel_sqrt_odd_prime_pow {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    ∀ (e : ℕ) (he : 1 ≤ e) (u : ZMod (p ^ e)), IsUnit u →
      IsSquare (modPHom p e he u) → IsSquare u := by
  intro e he
  induction e with
  | zero => omega
  | succ e' ih =>
    intro u hu hsq
    by_cases he0 : e' = 0
    · subst he0
      rcases hsq with ⟨r, hr⟩
      refine ⟨(r.val : ZMod (p ^ 1)), ?_⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have hhom : modPHom p 1 le_rfl ((r.val : ZMod (p ^ 1)) * (r.val : ZMod (p ^ 1))) =
          modPHom p 1 le_rfl u := by
        rw [map_mul, map_natCast, ZMod.natCast_zmod_val, ← hr]
      have hinj : Function.Injective (modPHom p 1 le_rfl) := by
        intro x y hxy
        have : NeZero (p ^ 1) := ⟨by simp [hp.ne_zero]⟩
        apply ZMod.val_injective (p ^ 1)
        have hx : (modPHom p 1 le_rfl x).val = x.val % p := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
          rw [ZMod.val_natCast]
        have hy : (modPHom p 1 le_rfl y).val = y.val % p := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y, map_natCast]
          rw [ZMod.val_natCast]
        have hlt1 : x.val < p := by simpa using ZMod.val_lt x
        have hlt2 : y.val < p := by simpa using ZMod.val_lt y
        have hval := congrArg ZMod.val hxy
        rw [hx, hy, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
        exact hval
      exact (hinj hhom).symm
    · have he'1 : 1 ≤ e' := by omega
      let proj : ZMod (p ^ (e' + 1)) →+* ZMod (p ^ e') :=
        ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ e')) (ZMod (p ^ e'))
      have hcomp : (modPHom p e' he'1).comp proj = modPHom p (e' + 1) he := by
        apply RingHom.ext; intro x
        have : NeZero (p ^ (e' + 1)) := ⟨pow_ne_zero (e' + 1) hp.ne_zero⟩
        rw [← ZMod.natCast_zmod_val x]; simp [modPHom, proj]
      have hu' : IsUnit (proj u) := hu.map proj
      have hsq' : IsSquare (modPHom p e' he'1 (proj u)) := by
        change IsSquare (((modPHom p e' he'1).comp proj) u)
        rw [hcomp]; exact hsq
      obtain ⟨r', hr'⟩ := ih he'1 (proj u) hu' hsq'
      have : NeZero (p ^ e') := ⟨pow_ne_zero e' hp.ne_zero⟩
      have : NeZero (p ^ (e' + 1)) := ⟨pow_ne_zero (e' + 1) hp.ne_zero⟩
      let r : ZMod (p ^ (e' + 1)) := (r'.val : ZMod (p ^ (e' + 1)))
      have hr_proj : proj r = r' := by
        simp only [r, proj, map_natCast, ZMod.natCast_zmod_val]
      have hdiff0 : proj (u - r * r) = 0 := by
        rw [map_sub, map_mul, hr_proj, hr', sub_self]
      -- So `p ^ e' ∣ (u - r * r).val`
      have hdvd : p ^ e' ∣ (u - r * r).val := by
        have h1 : (((u - r * r).val : ℕ) : ZMod (p ^ e')) = 0 := by
          rw [← map_natCast proj, ZMod.natCast_zmod_val, hdiff0]
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      rcases hdvd with ⟨q, hq⟩
      have hdiff_eq : u - r * r = (p : ZMod (p ^ (e' + 1))) ^ e' * (q : ZMod (p ^ (e' + 1))) := by
        have h1 : ((p ^ e' * q : ℕ) : ZMod (p ^ (e' + 1))) = u - r * r := by
          rw [← hq, ZMod.natCast_zmod_val]
        simpa using h1.symm
      -- `2 * r` is a unit in `ZMod (p ^ (e' + 1))`
      have hr_unit : IsUnit r := by
        rw [isUnit_zmod_prime_pow_iff hp he]
        intro h0
        have hru : modPHom p (e' + 1) he u = 0 := by
          have : modPHom p (e' + 1) he (u - r * r) = 0 := by
            rw [← hcomp]; simp [hdiff0]
          rw [map_sub, map_mul, h0, zero_mul, sub_zero] at this
          exact this
        exact (isUnit_zmod_prime_pow_iff hp he u).mp hu hru
      have h2r : IsUnit (2 * r) := (two_isUnit_odd_prime_pow hp hp2 he).mul hr_unit
      rcases h2r with ⟨w, hw⟩
      let r1 : ZMod (p ^ (e' + 1)) :=
        r + (p : ZMod (p ^ (e' + 1))) ^ e' * ((q : ZMod (p ^ (e' + 1))) * (w⁻¹ : (ZMod (p ^ (e' + 1)))ˣ))
      have hp2e : (p : ZMod (p ^ (e' + 1))) ^ e' * (p : ZMod (p ^ (e' + 1))) ^ e' = 0 := by
        rw [← pow_add]
        have hcast : ((p ^ (e' + e') : ℕ) : ZMod (p ^ (e' + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega))
        simpa using hcast
      refine ⟨r1, ?_⟩
      have hw_mul : (2 * r) * ((w⁻¹ : (ZMod (p ^ (e' + 1)))ˣ) : ZMod (p ^ (e' + 1))) = 1 := by
        rw [← hw]; exact Units.mul_inv w
      dsimp only [r1]
      calc u = r * r + (u - r * r) := by ring
        _ = r * r + (p : ZMod (p ^ (e' + 1))) ^ e' * (q : ZMod (p ^ (e' + 1))) * 1 := by
            rw [hdiff_eq, mul_one]
        _ = r * r + (p : ZMod (p ^ (e' + 1))) ^ e' * (q : ZMod (p ^ (e' + 1))) *
              ((2 * r) * ((w⁻¹ : (ZMod (p ^ (e' + 1)))ˣ) : ZMod (p ^ (e' + 1)))) := by rw [hw_mul]
        _ = _ := by
            have h0 : ((p : ZMod (p ^ (e' + 1))) ^ e' * (p : ZMod (p ^ (e' + 1))) ^ e') *
                (((q : ZMod (p ^ (e' + 1))) * (w⁻¹ : (ZMod (p ^ (e' + 1)))ˣ)) ^ 2) = 0 := by
              rw [hp2e, zero_mul]
            linear_combination -h0

/-- Two non-squares in `(ZMod p)ˣ` have a square ratio. -/
lemma nonsquare_div_nonsquare_isSquare {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    {u η : ZMod p} (hu : u ≠ 0) (hη : η ≠ 0) (hnu : ¬ IsSquare u) (hnη : ¬ IsSquare η) :
    IsSquare (u * η⁻¹) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  -- Multiply the set of nonzero squares S* by η: it's disjoint from S*, and |S*| = (p-1)/2, so S* ∪ η S* = (ZMod p) \ {0}
  let nz : Finset (ZMod p) := Finset.univ.erase 0
  let Sq : Finset (ZMod p) := nz.image (fun x : ZMod p => x ^ 2)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hp.two_le
    omega
  have hSq_card : 2 * Sq.card = nz.card := by
    have hsum : nz.card = ∑ y ∈ Sq, (nz.filter (fun x => x ^ 2 = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Sq, Finset.mem_image]
        exact ⟨fun hx => ⟨x ^ 2, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro y1 _ y2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
    rw [hsum]
    have hfib : ∀ y ∈ Sq, (nz.filter (fun x => x ^ 2 = y)).card = 2 := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hne : -a ≠ a := fun h => (mul_eq_zero.mp (show (2 : ZMod p) * a = 0 by linear_combination -h)).elim h2ne ha0
      have heq : nz.filter (fun x => x ^ 2 = a ^ 2) = {a, -a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩
          rcases mul_eq_zero.mp (show (x - a) * (x + a) = 0 by linear_combination hx) with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · rintro (rfl | rfl)
          · exact ⟨ha, rfl⟩
          · exact ⟨Finset.mem_erase.mpr ⟨neg_ne_zero.mpr ha0, Finset.mem_univ _⟩, by ring⟩
      rw [heq, Finset.card_pair hne.symm]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  let nSq : Finset (ZMod p) := Sq.image (fun t => η * t)
  have hdisj : Disjoint Sq nSq := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨t, ht, hEq⟩
    rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    apply hnη
    refine ⟨a * b⁻¹, ?_⟩
    have hmul : η = (a * b⁻¹) * (a * b⁻¹) := by
      have : η * b ^ 2 = a ^ 2 := hEq
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
      calc η = (η * b ^ 2) * (b ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ hb2]
        _ = a ^ 2 * (b ^ 2)⁻¹ := by rw [this]
        _ = (a * b⁻¹) * (a * b⁻¹) := by rw [sq, sq, mul_inv]; ring
    exact hmul
  have hsub : Sq ∪ nSq ⊆ nz := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      exact Finset.mem_erase.mpr ⟨pow_ne_zero 2 (Finset.mem_erase.mp ha).1, Finset.mem_univ _⟩
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
      exact Finset.mem_erase.mpr ⟨mul_ne_zero hη (pow_ne_zero 2 (Finset.mem_erase.mp ha).1), Finset.mem_univ _⟩
  have hcard_eq : (Sq ∪ nSq).card = nz.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective Sq (fun x y h => mul_left_cancel₀ hη h)]
    omega
  have hunion : Sq ∪ nSq = nz := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  have hu_mem : u ∈ Sq ∪ nSq := by rw [hunion]; exact Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  rcases Finset.mem_union.mp hu_mem with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    exact absurd ⟨a, by rw [sq]⟩ hnu
  · rcases Finset.mem_image.mp h2 with ⟨t, ht, hEq⟩
    rcases Finset.mem_image.mp ht with ⟨b, _, rfl⟩
    refine ⟨b, ?_⟩
    rw [← hEq, mul_comm η, mul_inv_cancel_right₀ hη, sq]

/-- Lifting a binary representation `u x^2 + v y^2 = 1` from `ZMod p` to `ZMod (p ^ e)` (`p` odd). -/
lemma exists_rep_one_binary_prime_pow {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {u v : ZMod (p ^ e)} (hu : IsUnit u) (hv : IsUnit v) :
    ∃ x y : ZMod (p ^ e), u * x ^ 2 + v * y ^ 2 = 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let f := modPHom p e he
  have hfu : f u ≠ 0 := (isUnit_zmod_prime_pow_iff hp he u).mp hu
  have hfv : f v ≠ 0 := (isUnit_zmod_prime_pow_iff hp he v).mp hv
  obtain ⟨x0, y0, hxy0⟩ := exists_rep_one_binary_prime hp hp2 hfu hfv
  by_cases hx0 : x0 ≠ 0
  · let y : ZMod (p ^ e) := (y0.val : ZMod (p ^ e))
    have hy_mod : f y = y0 := by simp [y, f]
    rcases hu with ⟨uu, huu⟩
    let w : ZMod (p ^ e) := (uu⁻¹ : (ZMod (p ^ e))ˣ) * (1 - v * y ^ 2)
    have hfw : f w = x0 ^ 2 := by
      have h1 : f u * f w = f (1 - v * y ^ 2) := by
        rw [← map_mul]; congr 1
        dsimp only [w]; rw [← huu, ← mul_assoc, Units.mul_inv, one_mul]
      simp only [map_sub, map_one, map_mul, map_pow, hy_mod] at h1
      apply mul_left_cancel₀ hfu
      linear_combination h1 - hxy0
    have hw_unit : IsUnit w := by
      rw [isUnit_zmod_prime_pow_iff hp he, hfw]
      exact pow_ne_zero 2 hx0
    obtain ⟨x, hx⟩ := hensel_sqrt_odd_prime_pow hp hp2 e he w hw_unit ⟨x0, by rw [hfw, sq]⟩
    refine ⟨x, y, ?_⟩
    have hux : u * x ^ 2 = 1 - v * y ^ 2 := by
      rw [sq, ← hx]
      dsimp only [w]; rw [← huu, ← mul_assoc, Units.mul_inv, one_mul]
    linear_combination hux
  · push Not at hx0
    have hy0 : y0 ≠ 0 := by
      intro h; rw [hx0, h] at hxy0; simp at hxy0
    let x : ZMod (p ^ e) := (x0.val : ZMod (p ^ e))
    have hx_mod : f x = x0 := by simp [x, f]
    rcases hv with ⟨vv, hvv⟩
    let w : ZMod (p ^ e) := (vv⁻¹ : (ZMod (p ^ e))ˣ) * (1 - u * x ^ 2)
    have hfw : f w = y0 ^ 2 := by
      have h1 : f v * f w = f (1 - u * x ^ 2) := by
        rw [← map_mul]; congr 1
        dsimp only [w]; rw [← hvv, ← mul_assoc, Units.mul_inv, one_mul]
      simp only [map_sub, map_one, map_mul, map_pow, hx_mod] at h1
      apply mul_left_cancel₀ hfv
      linear_combination h1 - hxy0
    have hw_unit : IsUnit w := by
      rw [isUnit_zmod_prime_pow_iff hp he, hfw]
      exact pow_ne_zero 2 hy0
    obtain ⟨y, hy⟩ := hensel_sqrt_odd_prime_pow hp hp2 e he w hw_unit ⟨y0, by rw [hfw, sq]⟩
    refine ⟨x, y, ?_⟩
    have hvy : v * y ^ 2 = 1 - u * x ^ 2 := by
      rw [sq, ← hy]
      dsimp only [w]; rw [← hvv, ← mul_assoc, Units.mul_inv, one_mul]
    linear_combination hvy

/-! ### Explicit isometries over `ZMod (p ^ e)` (`p` odd) -/

lemma isometric_swap {R : Type*} [CommRing R] (a b : R) : Isometric a b b a := by
  let M : Matrix (Fin 3) (Fin 3) R := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = -1 := by rw [Matrix.det_fin_three]; simp [M]
    rw [hdet]; exact isUnit_one.neg
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
    ring

lemma isometric_scale {R : Type*} [CommRing R] (a b : R) {t w : R} (ht : IsUnit t) (hw : IsUnit w) :
    Isometric a b (a * t ^ 2) (b * w ^ 2) := by
  let M : Matrix (Fin 3) (Fin 3) R :=
    Matrix.of ![![t, 0, 0], ![0, w, 0], ![0, 0, t * w]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = (t * w) ^ 2 := by rw [Matrix.det_fin_three]; simp [M]; ring
    rw [hdet]; exact (ht.mul hw).pow 2
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
    ring

/-- Binary orthogonal change of basis on coordinates `(0, 1)`:
if `u x^2 + v y^2 = 1`, then `⟨p^s u, p^s v, -p^(2s) uv⟩ ≃ ⟨p^s, p^s (uv), -p^(2s) (uv)⟩`. -/
lemma isometric_diag_same_val {R : Type*} [CommRing R] (q u v x y : R)
    (hxy : u * x ^ 2 + v * y ^ 2 = 1) :
    Isometric (q * u) (q * v) q (q * (u * v)) := by
  let M : Matrix (Fin 3) (Fin 3) R :=
    Matrix.of ![![x, -v * y, 0], ![y, u * x, 0], ![0, 0, 1]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hdet : M.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecTail_cons, vecHead_cons]
      linear_combination hxy
    rw [hdet]; exact isUnit_one
  · simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
    linear_combination (q * ξ 0 ^ 2 + q * u * v * ξ 1 ^ 2) * hxy

/-- Binary orthogonal change of basis on coordinates `(1, 2)` when `s = 0`:
if `v x^2 + (-u * v) y^2 = 1`, then `⟨u, q v, -q u v⟩ ≃ ⟨u, q, -q u⟩`. -/
lemma isometric_s_zero_reduce {R : Type*} [CommRing R] (u q v x y : R)
    (hxy : v * x ^ 2 + (-(u * v)) * y ^ 2 = 1) (hv : IsUnit v) :
    Isometric u (q * v) u q := by
  -- First send `⟨u, q v, -q u v⟩` to `⟨u, q, -q u v^2⟩`, then scale coord 2 by `v⁻¹`!
  rcases hv with ⟨vv, hvv⟩
  let M : Matrix (Fin 3) (Fin 3) R :=
    Matrix.of ![![1, 0, 0], ![0, x, u * v * y * (vv⁻¹ : Rˣ)], ![0, y, v * x * (vv⁻¹ : Rˣ)]]
  refine ⟨M, ?_, fun ξ => ?_⟩
  · have hv_inv : v * ((vv⁻¹ : Rˣ) : R) = 1 := by rw [← hvv]; exact Units.mul_inv vv
    have hdet : M.det = (vv⁻¹ : Rˣ) := by
      rw [Matrix.det_fin_three]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, vecTail_cons, vecHead_cons]
      linear_combination ((vv⁻¹ : Rˣ) : R) * hxy
    rw [hdet]; exact Units.isUnit vv⁻¹
  · have hv_inv : v * ((vv⁻¹ : Rˣ) : R) = 1 := by rw [← hvv]; exact Units.mul_inv vv
    have hv_inv2 : v ^ 2 * ((vv⁻¹ : Rˣ) : R) ^ 2 = 1 := by
      rw [← mul_pow, hv_inv, one_pow]
    simp only [QForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
    linear_combination (q * ξ 1 ^ 2 - q * u * v ^ 2 * ((vv⁻¹ : Rˣ) : R) ^ 2 * ξ 2 ^ 2) * hxy +
      (-q * u * ξ 2 ^ 2) * hv_inv2

/-! ### Invariants over `ZMod (p ^ e)` (`p` odd) -/

/-- An isometry preserves `BForm` when `2` is a unit. -/
lemma BForm_preserved_of_isometric {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {a b c d : ZMod (p ^ e)} {M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ e))}
    (hQ : ∀ ξ, QForm a b (M.mulVec ξ) = QForm c d ξ) (x y : Fin 3 → ZMod (p ^ e)) :
    BForm a b (M.mulVec x) (M.mulVec y) = BForm c d x y := by
  have h2u := two_isUnit_odd_prime_pow hp hp2 he
  have hadd := hQ (x + y)
  rw [Matrix.mulVec_add, QForm_add, QForm_add, hQ x, hQ y] at hadd
  have h2 : 2 * (BForm a b (M.mulVec x) (M.mulVec y) - BForm c d x y) = 0 := by
    linear_combination hadd
  exact sub_eq_zero.mp (h2u.mul_right_eq_zero.mp h2)

/-- Number of vectors in `(ZMod (p ^ e))^3` whose `BForm` vanishes mod `p ^ m`. -/
private def kernelSet (p e m : ℕ) [NeZero (p ^ e)] (a b : ZMod (p ^ e)) :
    Finset (Fin 3 → ZMod (p ^ e)) :=
  Finset.univ.filter fun x =>
    ∀ y : Fin 3 → ZMod (p ^ e), (p : ZMod (p ^ e)) ^ (e - m) * BForm a b x y = 0

lemma card_mul_eq_zero_zmod {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (he : 1 ≤ e)
    (m : ℕ) (hm : m ≤ e) (c : ZMod (p ^ e)) :
    (Finset.univ.filter fun x : ZMod (p ^ e) =>
      (p : ZMod (p ^ e)) ^ (e - m) * (c * x) = 0).card =
    p ^ (e - m + min m (valP p e c)) := by
  have hmem : ∀ x : ZMod (p ^ e),
      (p : ZMod (p ^ e)) ^ (e - m) * (c * x) = 0 ↔ m - min m (valP p e c) ≤ valP p e x := by
    intro x
    rw [pow_mul_eq_zero_iff hp he m hm, valP_mul hp he]
    have hvc := valP_le p e hp he c
    have hvx := valP_le p e hp he x
    omega
  set d := m - min m (valP p e c)
  have hd : d ≤ e := by omega
  have hset : Finset.univ.filter (fun x : ZMod (p ^ e) =>
        (p : ZMod (p ^ e)) ^ (e - m) * (c * x) = 0) =
      (Finset.range (p ^ (e - d))).image (fun q => ((p ^ d * q : ℕ) : ZMod (p ^ e))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    rw [hmem, ← pow_dvd_val_iff_le_valP hp he d hd]
    constructor
    · rintro ⟨q, hq⟩
      have hlt : x.val < p ^ e := ZMod.val_lt x
      have hqlt : q < p ^ (e - d) := by
        have hpe : p ^ e = p ^ d * p ^ (e - d) := by rw [← pow_add, Nat.add_sub_cancel' hd]
        rw [hq, hpe] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      exact ⟨q, hqlt, by rw [← hq, ZMod.natCast_zmod_val]⟩
    · rintro ⟨q, _, rfl⟩
      have hpe : p ^ d ∣ p ^ e := Nat.pow_dvd_pow p hd
      rw [ZMod.val_natCast]
      exact Nat.dvd_mod_iff hpe |>.mpr (dvd_mul_right _ _)
  rw [hset, Finset.card_image_of_injOn]
  · rw [Finset.card_range]; congr 1; omega
  · intro q1 hq1 q2 hq2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hq1 hq2
    have hpe : p ^ e = p ^ d * p ^ (e - d) := by rw [← pow_add, Nat.add_sub_cancel' hd]
    have hlt1 : p ^ d * q1 < p ^ e := by rw [hpe]; exact Nat.mul_lt_mul_of_pos_left hq1 (pow_pos hp.pos _)
    have hlt2 : p ^ d * q2 < p ^ e := by rw [hpe]; exact Nat.mul_lt_mul_of_pos_left hq2 (pow_pos hp.pos _)
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hval

private lemma card_kernelSet {p e : ℕ} [NeZero (p ^ e)] (hp : Nat.Prime p) (he : 1 ≤ e)
    (m : ℕ) (hm : m ≤ e) (a b : ZMod (p ^ e)) :
    (kernelSet p e m a b).card =
      p ^ (3 * (e - m) + min m (valP p e a) + min m (valP p e b) +
        min m (valP p e (a * b))) := by
  have hiff : ∀ x : Fin 3 → ZMod (p ^ e),
      x ∈ kernelSet p e m a b ↔
        (p : ZMod (p ^ e)) ^ (e - m) * (a * x 0) = 0 ∧
        (p : ZMod (p ^ e)) ^ (e - m) * (b * x 1) = 0 ∧
        (p : ZMod (p ^ e)) ^ (e - m) * ((a * b) * x 2) = 0 := by
    intro x
    simp only [kernelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h ![1, 0, 0]; simpa [BForm] using this
      · have := h ![0, 1, 0]; simpa [BForm] using this
      · have := h ![0, 0, 1]
        simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons, mul_zero, add_zero, mul_one, zero_sub, mul_neg,
          neg_eq_zero] at this
        simpa [mul_assoc] using this
    · rintro ⟨h0, h1, h2⟩ y
      simp only [BForm]
      have h2' : (p : ZMod (p ^ e)) ^ (e - m) * (a * b * x 2) = 0 := h2
      linear_combination y 0 * h0 + y 1 * h1 - y 2 * h2'
  let S0 := Finset.univ.filter fun t : ZMod (p ^ e) => (p : ZMod (p ^ e)) ^ (e - m) * (a * t) = 0
  let S1 := Finset.univ.filter fun t : ZMod (p ^ e) => (p : ZMod (p ^ e)) ^ (e - m) * (b * t) = 0
  let S2 := Finset.univ.filter fun t : ZMod (p ^ e) => (p : ZMod (p ^ e)) ^ (e - m) * ((a * b) * t) = 0
  have heq : kernelSet p e m a b = Fintype.piFinset (![S0, S1, S2]) := by
    ext x
    rw [hiff, Fintype.mem_piFinset, forall_fin_three]
    simp [S0, S1, S2]
  rw [heq, Fintype.card_piFinset, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vecTail_cons, vecHead_cons]
  rw [card_mul_eq_zero_zmod hp he m hm a, card_mul_eq_zero_zmod hp he m hm b,
    card_mul_eq_zero_zmod hp he m hm (a * b), ← pow_add, ← pow_add]
  congr 1; omega

/-- Family invariant: isometric forms over `ZMod (p ^ e)` (`p` odd) with ordered valuations
have the exact same valuation pair `(s, r)`. -/
lemma valP_eq_of_isometric_odd {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {a b c d : ZMod (p ^ e)} (hab : valP p e a ≤ valP p e b) (hcd : valP p e c ≤ valP p e d)
    (hiso : Isometric a b c d) :
    valP p e a = valP p e c ∧ valP p e b = valP p e d := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hsum_eq : ∀ m ≤ e,
      min m (valP p e a) + min m (valP p e b) + min m (valP p e (a * b)) =
      min m (valP p e c) + min m (valP p e d) + min m (valP p e (c * d)) := by
    intro m hm
    rcases hiso with ⟨M, hM, hQ⟩
    obtain ⟨Minv, hMM, hMinvM, _⟩ := matrix_inv_of_isUnit_det M hM
    have hcard : (kernelSet p e m c d).card = (kernelSet p e m a b).card := by
      refine Finset.card_bij (fun x _ => M.mulVec x) ?_ ?_ ?_
      · intro x hx
        simp only [kernelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        intro y
        have hy : y = M.mulVec (Minv.mulVec y) := by
          rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
        rw [hy, BForm_preserved_of_isometric hp hp2 he hQ]
        exact hx (Minv.mulVec y)
      · intro x1 _ x2 _ h
        have h1 := congrArg Minv.mulVec h
        simpa [Matrix.mulVec_mulVec, hMinvM] using h1
      · intro y hy
        refine ⟨Minv.mulVec y, ?_, ?_⟩
        · simp only [kernelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          intro z
          have h1 := hy (M.mulVec z)
          rw [← BForm_preserved_of_isometric hp hp2 he hQ (Minv.mulVec y) z]
          have hmy : M.mulVec (Minv.mulVec y) = y := by
            rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
          rwa [hmy]
        · rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [card_kernelSet hp he m hm, card_kernelSet hp he m hm] at hcard
    have hexp := Nat.pow_right_injective hp.two_le hcard
    omega
  have hae := valP_le p e hp he a
  have hbe := valP_le p e hp he b
  have hce := valP_le p e hp he c
  have hde := valP_le p e hp he d
  have habm : valP p e (a * b) = min (valP p e a + valP p e b) e := valP_mul hp he a b
  have hcdm : valP p e (c * d) = min (valP p e c + valP p e d) e := valP_mul hp he c d
  -- `s = a`, `r = b`, `w = min (s + r) e`: notice `s ≤ r ≤ w ≤ e`!
  have hs_eq : valP p e a = valP p e c := by
    by_contra hne
    wlog hlt : valP p e a < valP p e c generalizing a b c d
    · exact this hcd hab hiso.symm (fun m hm => (hsum_eq m hm).symm) hce hde hae hbe hcdm habm
        (Ne.symm hne) (by omega)
    have h1 := hsum_eq (valP p e a + 1) (by omega)
    rw [habm, hcdm] at h1
    omega
  refine ⟨hs_eq, ?_⟩
  by_contra hne
  wlog hlt : valP p e b < valP p e d generalizing a b c d
  · exact this hcd hab hiso.symm (fun m hm => (hsum_eq m hm).symm) hce hde hae hbe hcdm habm
      hs_eq.symm (Ne.symm hne) (by omega)
  have h1 := hsum_eq (valP p e b + 1) (by omega)
  rw [habm, hcdm] at h1
  omega

/-- Extract the leading unit mod `p` of `x` when `valP p e x = s < e`. -/
lemma leading_unit_isSquare_inv {p e : ℕ} (hp : Nat.Prime p) (_hp2 : p ≠ 2) (he : 1 ≤ e)
    {s : ℕ} (hs : s < e) {u v : ZMod (p ^ e)} (hu : IsUnit u) (hv : IsUnit v)
    {b d : ZMod (p ^ e)} (hb : s < valP p e b) (hd : s < valP p e d)
    (hiso : Isometric ((p : ZMod (p ^ e)) ^ s * u) b ((p : ZMod (p ^ e)) ^ s * v) d) :
    IsSquare (modPHom p e he u) ↔ IsSquare (modPHom p e he v) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  -- For any `a = p^s * u`, `b` with `valP b > s`, every value `Q(x)` with `valP(Q(x)) = s`
  -- has `Q(x) = p^s * w` where `IsSquare (modP w) ↔ IsSquare (modP u)`!
  have hchar : ∀ {u0 b0 : ZMod (p ^ e)}, IsUnit u0 → s < valP p e b0 →
      ∀ x : Fin 3 → ZMod (p ^ e),
        (∃ w : ZMod (p ^ e), IsUnit w ∧ IsSquare (modPHom p e he w) ∧
          QForm ((p : ZMod (p ^ e)) ^ s * u0) b0 x = (p : ZMod (p ^ e)) ^ s * w) →
        IsSquare (modPHom p e he u0) := by
    intro u0 b0 hu0 hb0 x ⟨w, hw, hwsq, hqx⟩
    -- Compare `(p^(e - (s + 1))) * Q(x) = (p^(e - (s + 1))) * (p^s * w)`!
    -- Since `valP b0 ≥ s + 1` and `valP (p^s u0 * b0) ≥ s + 1`, the `b0` and `a0*b0` terms vanish after `* p^(e-(s+1))`!
    have hmul := congrArg (fun t => (p : ZMod (p ^ e)) ^ (e - (s + 1)) * t) hqx
    have hb0_kill : (p : ZMod (p ^ e)) ^ (e - (s + 1)) * b0 = 0 :=
      (pow_mul_eq_zero_iff hp he (s + 1) (by omega) b0).mpr (by omega)
    have hab0_kill : (p : ZMod (p ^ e)) ^ (e - (s + 1)) * (((p : ZMod (p ^ e)) ^ s * u0) * b0) = 0 := by
      rw [pow_mul_eq_zero_iff hp he (s + 1) (by omega), valP_mul hp he]
      have h1 : valP p e ((p : ZMod (p ^ e)) ^ s * u0) = s := valP_pow_mul_unit hp he s (by omega) hu0
      omega
    have heq0 : (p : ZMod (p ^ e)) ^ (e - 1) * (u0 * x 0 ^ 2 - w) = 0 := by
      have hpow : (p : ZMod (p ^ e)) ^ (e - (s + 1)) * (p : ZMod (p ^ e)) ^ s =
          (p : ZMod (p ^ e)) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
      simp only [QForm] at hmul
      linear_combination hmul - (x 1 ^ 2) * hb0_kill + (x 2 ^ 2) * hab0_kill -
        (u0 * x 0 ^ 2 - w) * hpow
    -- Therefore `p ∣ (u0 * x 0 ^ 2 - w).val`, so `modP (u0 * x 0 ^ 2) = modP w`!
    have hmod : modPHom p e he (u0 * x 0 ^ 2) = modPHom p e he w := by
      have hval : 1 ≤ valP p e (u0 * x 0 ^ 2 - w) :=
        (pow_mul_eq_zero_iff hp he 1 he _).mp heq0
      have hdvd : p ∣ (u0 * x 0 ^ 2 - w).val := by
        simpa using (pow_dvd_val_iff_le_valP hp he 1 he _).mpr hval
      have h0 : modPHom p e he (u0 * x 0 ^ 2 - w) = 0 := by
        rw [← ZMod.natCast_zmod_val (u0 * x 0 ^ 2 - w), map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    rw [map_mul, map_pow] at hmod
    have hx0_ne : modPHom p e he (x 0) ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow (by decide), mul_zero] at hmod
      exact ((isUnit_zmod_prime_pow_iff hp he w).mp hw) hmod.symm
    rcases hwsq with ⟨r, hr⟩
    refine ⟨r * (modPHom p e he (x 0))⁻¹, ?_⟩
    have h1 : modPHom p e he u0 * (modPHom p e he (x 0)) ^ 2 = r * r := by rw [hmod, hr]
    calc modPHom p e he u0 = (modPHom p e he u0 * (modPHom p e he (x 0)) ^ 2) *
          ((modPHom p e he (x 0)) ^ 2)⁻¹ := by
            rw [mul_inv_cancel_right₀ (pow_ne_zero 2 hx0_ne)]
      _ = (r * r) * ((modPHom p e he (x 0)) ^ 2)⁻¹ := by rw [h1]
      _ = (r * (modPHom p e he (x 0))⁻¹) * (r * (modPHom p e he (x 0))⁻¹) := by
            rw [sq, mul_inv]; ring
  constructor
  · intro husq
    rcases hiso.symm with ⟨M, _, hQ⟩
    apply hchar hv hd (M.mulVec ![1, 0, 0])
    refine ⟨u, hu, husq, ?_⟩
    rw [hQ]; simp [QForm]
  · intro hvsq
    rcases hiso with ⟨M, _, hQ⟩
    apply hchar hu hb (M.mulVec ![1, 0, 0])
    refine ⟨v, hv, hvsq, ?_⟩
    rw [hQ]; simp [QForm]

/-- Secondary invariant `I_2`: for `1 ≤ s < r < e`, `IsSquare (modP v)` is preserved. -/
lemma second_unit_isSquare_inv {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {s r : ℕ} (hs1 : 1 ≤ s) (hsr : s < r) (hre : r < e)
    {a1 a2 v1 v2 : ZMod (p ^ e)} (ha1 : valP p e a1 = s) (ha2 : valP p e a2 = s)
    (hv1 : IsUnit v1) (hv2 : IsUnit v2)
    (hiso : Isometric a1 ((p : ZMod (p ^ e)) ^ r * v1) a2 ((p : ZMod (p ^ e)) ^ r * v2)) :
    IsSquare (modPHom p e he v1) ↔ IsSquare (modPHom p e he v2) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hdir : ∀ {a0 a0' v0 v0' : ZMod (p ^ e)},
      valP p e a0 = s → valP p e a0' = s → IsUnit v0 → IsUnit v0' →
      Isometric a0 ((p : ZMod (p ^ e)) ^ r * v0) a0' ((p : ZMod (p ^ e)) ^ r * v0') →
      IsSquare (modPHom p e he v0') → IsSquare (modPHom p e he v0) := by
    intro a0 a0' v0 v0' ha0 ha0' hv0 hv0' hM hv0'sq
    rcases hM with ⟨M, hMdet, hQ⟩
    obtain ⟨Minv, hMM, _, _⟩ := matrix_inv_of_isUnit_det M hMdet
    let x := M.mulVec ![0, 1, 0]
    have hQx : QForm a0 ((p : ZMod (p ^ e)) ^ r * v0) x = (p : ZMod (p ^ e)) ^ r * v0' := by
      rw [hQ]; simp [QForm]
    -- `![0, 1, 0] ∈ kernelSet p e r a0' (p^r * v0')`, so `x ∈ kernelSet p e r a0 (p^r * v0)`!
    have hx_ker : (p : ZMod (p ^ e)) ^ (e - r) * (a0 * x 0) = 0 := by
      have hB : BForm a0 ((p : ZMod (p ^ e)) ^ r * v0) x ![1, 0, 0] =
          BForm a0' ((p : ZMod (p ^ e)) ^ r * v0') ![0, 1, 0] (Minv.mulVec ![1, 0, 0]) := by
        have h1 : ![1, 0, 0] = M.mulVec (Minv.mulVec ![1, 0, 0]) := by
          rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
        conv_lhs => rw [h1]
        exact BForm_preserved_of_isometric hp hp2 he hQ _ _
      have hL : BForm a0 ((p : ZMod (p ^ e)) ^ r * v0) x ![1, 0, 0] = a0 * x 0 := by
        simp [BForm]
      have hR : (p : ZMod (p ^ e)) ^ (e - r) *
          BForm a0' ((p : ZMod (p ^ e)) ^ r * v0') ![0, 1, 0] (Minv.mulVec ![1, 0, 0]) = 0 := by
        simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          vecTail_cons, vecHead_cons, mul_zero, zero_mul, zero_add, sub_zero, mul_one]
        have h0 : (p : ZMod (p ^ e)) ^ (e - r) * (p : ZMod (p ^ e)) ^ r = 0 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega), ← Nat.cast_pow]
          exact ZMod.natCast_self (p ^ e)
        linear_combination (v0' * Minv.mulVec ![1, 0, 0] 1) * h0
      rw [← hL, hB]; exact hR
    -- Hence `valP (x 0) ≥ r - s`, so `valP (a0 * x 0 ^ 2) ≥ s + 2(r - s) = 2r - s ≥ r + 1`!
    have hx0_val : r - s ≤ valP p e (x 0) := by
      have h1 := (pow_mul_eq_zero_iff hp he r (by omega) (a0 * x 0)).mp hx_ker
      rw [valP_mul hp he, ha0] at h1
      omega
    have ha0x0_kill : (p : ZMod (p ^ e)) ^ (e - (r + 1)) * (a0 * x 0 ^ 2) = 0 := by
      rw [pow_mul_eq_zero_iff hp he (r + 1) (by omega), valP_mul hp he, sq, valP_mul hp he, ha0]
      omega
    have hab0_kill : (p : ZMod (p ^ e)) ^ (e - (r + 1)) * (a0 * ((p : ZMod (p ^ e)) ^ r * v0)) = 0 := by
      rw [pow_mul_eq_zero_iff hp he (r + 1) (by omega), valP_mul hp he, ha0,
        valP_pow_mul_unit hp he r (by omega) hv0]
      omega
    have hmul := congrArg (fun t => (p : ZMod (p ^ e)) ^ (e - (r + 1)) * t) hQx
    have heq0 : (p : ZMod (p ^ e)) ^ (e - 1) * (v0 * x 1 ^ 2 - v0') = 0 := by
      have hpow : (p : ZMod (p ^ e)) ^ (e - (r + 1)) * (p : ZMod (p ^ e)) ^ r =
          (p : ZMod (p ^ e)) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
      simp only [QForm] at hmul
      linear_combination hmul - ha0x0_kill + (x 2 ^ 2) * hab0_kill - (v0 * x 1 ^ 2 - v0') * hpow
    have hmod : modPHom p e he (v0 * x 1 ^ 2) = modPHom p e he v0' := by
      have hval := (pow_mul_eq_zero_iff hp he 1 he _).mp heq0
      have hdvd : p ∣ (v0 * x 1 ^ 2 - v0').val := by
        simpa using (pow_dvd_val_iff_le_valP hp he 1 he _).mpr hval
      have h0 : modPHom p e he (v0 * x 1 ^ 2 - v0') = 0 := by
        rw [← ZMod.natCast_zmod_val (v0 * x 1 ^ 2 - v0'), map_natCast, ZMod.natCast_eq_zero_iff]
        exact hdvd
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    rw [map_mul, map_pow] at hmod
    have hx1_ne : modPHom p e he (x 1) ≠ 0 := by
      intro hx1
      rw [hx1, zero_pow (by decide), mul_zero] at hmod
      exact ((isUnit_zmod_prime_pow_iff hp he v0').mp hv0') hmod.symm
    rcases hv0'sq with ⟨t, ht⟩
    refine ⟨t * (modPHom p e he (x 1))⁻¹, ?_⟩
    have h1 : modPHom p e he v0 * (modPHom p e he (x 1)) ^ 2 = t * t := by rw [hmod, ht]
    calc modPHom p e he v0 = (modPHom p e he v0 * (modPHom p e he (x 1)) ^ 2) *
          ((modPHom p e he (x 1)) ^ 2)⁻¹ := by
            rw [mul_inv_cancel_right₀ (pow_ne_zero 2 hx1_ne)]
      _ = (t * t) * ((modPHom p e he (x 1)) ^ 2)⁻¹ := by rw [h1]
      _ = (t * (modPHom p e he (x 1))⁻¹) * (t * (modPHom p e he (x 1))⁻¹) := by
            rw [sq, mul_inv]; ring
  exact ⟨fun h => hdir ha2 ha1 hv2 hv1 hiso.symm h, fun h => hdir ha1 ha2 hv1 hv2 hiso h⟩

/-- Diagonal family invariant (`1 ≤ s = r < e`): `(p^s, p^s)` and `(p^s, p^s * η)` are non-isometric
when `η` is a non-square mod `p`. -/
lemma diag_odd_not_isometric {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {s : ℕ} (hs1 : 1 ≤ s) (hse : s < e)
    {η : ZMod (p ^ e)} (hηu : IsUnit η) (hηnsq : ¬ IsSquare (modPHom p e he η)) :
    ¬ Isometric ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s)
        ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * η) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro hiso
  -- For `a = p^s u, b = p^s v` with `1 ≤ s < e`, the existence of `x ∉ kernelSet (s+1)` with
  -- `p^(e-(s+1)) * Q(x) = 0` holds iff `IsSquare (-(modP u * modP v))`!
  have hchar : ∀ {v : ZMod (p ^ e)}, IsUnit v →
      ((∃ x : Fin 3 → ZMod (p ^ e),
        x ∉ kernelSet p e (s + 1) ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * v) ∧
        (p : ZMod (p ^ e)) ^ (e - (s + 1)) *
          QForm ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * v) x = 0) ↔
      IsSquare (-(modPHom p e he v))) := by
    intro v hv
    have hpow : (p : ZMod (p ^ e)) ^ (e - (s + 1)) * (p : ZMod (p ^ e)) ^ s =
        (p : ZMod (p ^ e)) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
    have h2s : (p : ZMod (p ^ e)) ^ (e - (s + 1)) *
        ((p : ZMod (p ^ e)) ^ s * ((p : ZMod (p ^ e)) ^ s * v)) = 0 := by
      rw [pow_mul_eq_zero_iff hp he (s + 1) (by omega), valP_mul hp he,
        show valP p e ((p : ZMod (p ^ e)) ^ s) = s by
          simpa using valP_pow_mul_unit hp he s (by omega) isUnit_one,
        valP_pow_mul_unit hp he s (by omega) hv]
      omega
    have hker : ∀ x : Fin 3 → ZMod (p ^ e),
        x ∈ kernelSet p e (s + 1) ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * v) ↔
          modPHom p e he (x 0) = 0 ∧ modPHom p e he (x 1) = 0 := by
      intro x
      simp only [kernelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod0 : ∀ t : ZMod (p ^ e),
          (p : ZMod (p ^ e)) ^ (e - 1) * t = 0 ↔ modPHom p e he t = 0 := by
        intro t
        rw [pow_mul_eq_zero_iff hp he 1 he t, ← pow_dvd_val_iff_le_valP hp he 1 he t, pow_one]
        conv_rhs => rw [← ZMod.natCast_zmod_val t, map_natCast, ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        have h0 : (p : ZMod (p ^ e)) ^ (e - 1) * x 0 = 0 := by
          have := h ![1, 0, 0]
          simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            vecTail_cons, vecHead_cons, mul_one, mul_zero, add_zero, sub_zero] at this
          rw [← mul_assoc, hpow] at this; exact this
        have h1 : (p : ZMod (p ^ e)) ^ (e - 1) * (v * x 1) = 0 := by
          have := h ![0, 1, 0]
          simp only [BForm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            vecTail_cons, vecHead_cons, mul_one, mul_zero, zero_add, sub_zero] at this
          linear_combination this - (v * x 1) * hpow
        have hvne : modPHom p e he v ≠ 0 := (isUnit_zmod_prime_pow_iff hp he v).mp hv
        have h1' : modPHom p e he (v * x 1) = 0 := (hmod0 _).mp h1
        rw [map_mul] at h1'
        exact ⟨(hmod0 _).mp h0, (mul_eq_zero.mp h1').resolve_left hvne⟩
      · rintro ⟨h0, h1⟩ y
        have h0' : (p : ZMod (p ^ e)) ^ (e - 1) * x 0 = 0 := (hmod0 _).mpr h0
        have h1' : (p : ZMod (p ^ e)) ^ (e - 1) * x 1 = 0 := (hmod0 _).mpr h1
        simp only [BForm]
        linear_combination (y 0) * h0' + (v * y 1) * h1' +
          (x 0 * y 0 + v * x 1 * y 1) * hpow - (x 2 * y 2) * h2s
    have hQmod : ∀ x : Fin 3 → ZMod (p ^ e),
        (p : ZMod (p ^ e)) ^ (e - (s + 1)) *
          QForm ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * v) x = 0 ↔
        modPHom p e he (x 0) ^ 2 + modPHom p e he v * modPHom p e he (x 1) ^ 2 = 0 := by
      intro x
      have heq : (p : ZMod (p ^ e)) ^ (e - (s + 1)) *
          QForm ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * v) x =
          (p : ZMod (p ^ e)) ^ (e - 1) * (x 0 ^ 2 + v * x 1 ^ 2) := by
        simp only [QForm]
        linear_combination (x 0 ^ 2 + v * x 1 ^ 2) * hpow - (x 2 ^ 2) * h2s
      rw [heq, pow_mul_eq_zero_iff hp he 1 he _, ← pow_dvd_val_iff_le_valP hp he 1 he _, pow_one]
      have hcast : modPHom p e he (x 0 ^ 2 + v * x 1 ^ 2) =
          modPHom p e he (x 0) ^ 2 + modPHom p e he v * modPHom p e he (x 1) ^ 2 := by
        simp [map_add, map_mul, map_pow]
      rw [← hcast]
      conv_rhs => rw [← ZMod.natCast_zmod_val (x 0 ^ 2 + v * x 1 ^ 2), map_natCast,
        ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨x, hxker, hxq⟩
      rw [hker] at hxker
      rw [hQmod] at hxq
      have hx1 : modPHom p e he (x 1) ≠ 0 := by
        intro h1
        rw [h1, zero_pow (by decide), mul_zero, add_zero] at hxq
        exact hxker ⟨sq_eq_zero_iff.mp hxq, h1⟩
      refine ⟨modPHom p e he (x 0) * (modPHom p e he (x 1))⁻¹, ?_⟩
      have h1 : -(modPHom p e he v) * (modPHom p e he (x 1)) ^ 2 = modPHom p e he (x 0) ^ 2 := by
        linear_combination -hxq
      calc -(modPHom p e he v) = (-(modPHom p e he v) * (modPHom p e he (x 1)) ^ 2) *
            ((modPHom p e he (x 1)) ^ 2)⁻¹ := by
              rw [mul_inv_cancel_right₀ (pow_ne_zero 2 hx1)]
        _ = modPHom p e he (x 0) ^ 2 * ((modPHom p e he (x 1)) ^ 2)⁻¹ := by rw [h1]
        _ = _ := by rw [sq, sq, mul_inv]; ring
    · rintro ⟨r, hr⟩
      let x : Fin 3 → ZMod (p ^ e) := ![(r.val : ZMod (p ^ e)), 1, 0]
      refine ⟨x, ?_, ?_⟩
      · rw [hker]; simp [x]
      · rw [hQmod]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
          map_natCast, ZMod.natCast_zmod_val, map_one, one_pow, mul_one]
        rw [sq, ← hr, neg_add_cancel]
  -- Since `Isometric` preserves the LHS predicate of `hchar`, `IsSquare (-1) ↔ IsSquare (-modP η)`!
  have hpres : ∀ {a b c d : ZMod (p ^ e)}, Isometric a b c d →
      ((∃ x, x ∉ kernelSet p e (s + 1) a b ∧ (p : ZMod (p ^ e)) ^ (e - (s + 1)) * QForm a b x = 0) ↔
       (∃ x, x ∉ kernelSet p e (s + 1) c d ∧ (p : ZMod (p ^ e)) ^ (e - (s + 1)) * QForm c d x = 0)) := by
    intro a b c d hM
    have hdir : ∀ {a0 b0 c0 d0 : ZMod (p ^ e)}, Isometric a0 b0 c0 d0 →
        (∃ x, x ∉ kernelSet p e (s + 1) c0 d0 ∧ (p : ZMod (p ^ e)) ^ (e - (s + 1)) * QForm c0 d0 x = 0) →
        (∃ x, x ∉ kernelSet p e (s + 1) a0 b0 ∧ (p : ZMod (p ^ e)) ^ (e - (s + 1)) * QForm a0 b0 x = 0) := by
      rintro a0 b0 c0 d0 ⟨M, hMdet, hQ⟩ ⟨x, hxker, hxq⟩
      refine ⟨M.mulVec x, ?_, ?_⟩
      · intro hmem
        apply hxker
        simp only [kernelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        intro y
        rw [← BForm_preserved_of_isometric hp hp2 he hQ]
        exact hmem (M.mulVec y)
      · rw [hQ]; exact hxq
    exact ⟨hdir hM.symm, hdir hM⟩
  have hchar1 : (∃ x, x ∉ kernelSet p e (s + 1) ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s) ∧
      (p : ZMod (p ^ e)) ^ (e - (s + 1)) * QForm ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s) x = 0) ↔
      IsSquare (-(modPHom p e he 1)) := by
    simpa [mul_one] using hchar isUnit_one
  have h1 := hchar1.symm.trans ((hpres hiso).trans (hchar hηu))
  rw [map_one] at h1
  -- Contradiction: `IsSquare (-1) ↔ IsSquare (-(modP η))` contradicts `¬ IsSquare (modP η)`!
  by_cases hneg1 : IsSquare (-1 : ZMod p)
  · rcases hneg1 with ⟨i, hi⟩
    rcases h1.mp ⟨i, hi⟩ with ⟨r, hr⟩
    apply hηnsq
    refine ⟨r * i⁻¹, ?_⟩
    have hi0 : i ≠ 0 := by intro h; rw [h, mul_zero] at hi; exact neg_ne_zero.mpr one_ne_zero hi
    calc modPHom p e he η = -(-modPHom p e he η) := by ring
      _ = -(r * r) := by rw [hr]
      _ = (-1) * (r * r) := by ring
      _ = (i * i) * (r * r) := by rw [← hi]
      _ = (r * i) * (r * i) := by ring
      _ = (r * i⁻¹) * (r * i⁻¹) := by
          have hi4 : i * i * (i⁻¹ * i⁻¹) = 1 := by
            rw [mul_mul_mul_comm, mul_inv_cancel₀ hi0, one_mul]
          have hsq1 : i ^ 2 = -1 := by rw [sq, ← hi]
          have hsqi : (i⁻¹) ^ 2 = -1 := by
            have : i ^ 2 * (i⁻¹) ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hi0, one_pow]
            rw [hsq1] at this; linear_combination -this
          rw [show (r * i) * (r * i) = r ^ 2 * i ^ 2 by ring,
              show (r * i⁻¹) * (r * i⁻¹) = r ^ 2 * (i⁻¹) ^ 2 by ring, hsq1, hsqi]
  · have hnegη : ¬ IsSquare (-(modPHom p e he η)) := fun h => hneg1 (h1.mpr h)
    have hηne : modPHom p e he η ≠ 0 := (isUnit_zmod_prime_pow_iff hp he η).mp hηu
    have hsq_div := nonsquare_div_nonsquare_isSquare hp hp2
      (neg_ne_zero.mpr hηne) (neg_ne_zero.mpr (one_ne_zero (α := ZMod p))) hnegη hneg1
    have heq : (-(modPHom p e he η)) * (-1 : ZMod p)⁻¹ = modPHom p e he η := by
      rw [inv_neg, inv_one]; ring
    rw [heq] at hsq_div
    exact hηnsq hsq_div

/-! ### Full count `N(p ^ e) = 2 * e ^ 2 + 2` -/

/-- Canonical finite index type of the `2 * e ^ 2 + 2` isomorphism classes over `ZMod (p ^ e)`. -/
private inductive OddClass (e : ℕ) : Type
  | zero : OddClass e                                    -- 1: (0, 0)
  | bZero (s : Fin e) (b : Bool) : OddClass e            -- 2e: (p^s u, 0)
  | unitBoth : OddClass e                                -- 1: (1, 1)
  | sZero (r : Fin (e - 1)) (b : Bool) : OddClass e      -- 2(e-1): (u, p^(r+1))
  | diagPos (s : Fin (e - 1)) (b : Bool) : OddClass e    -- 2(e-1): (p^(s+1), p^(s+1) v)
  | strictPos (s r : Fin (e - 1)) (hsr : s.1 < r.1) (b1 b2 : Bool) : OddClass e -- 2(e-1)(e-2)
  deriving DecidableEq

/-- Representative pair in `ZMod (p ^ e) × ZMod (p ^ e)` for each `OddClass e`. -/
private def oddClassRep (p e : ℕ) (η : ZMod (p ^ e)) : OddClass e → ZMod (p ^ e) × ZMod (p ^ e)
  | .zero => (0, 0)
  | .bZero s false => ((p : ZMod (p ^ e)) ^ s.1, 0)
  | .bZero s true => ((p : ZMod (p ^ e)) ^ s.1 * η, 0)
  | .unitBoth => (1, 1)
  | .sZero r false => (1, (p : ZMod (p ^ e)) ^ (r.1 + 1))
  | .sZero r true => (η, (p : ZMod (p ^ e)) ^ (r.1 + 1))
  | .diagPos s false => ((p : ZMod (p ^ e)) ^ (s.1 + 1), (p : ZMod (p ^ e)) ^ (s.1 + 1))
  | .diagPos s true => ((p : ZMod (p ^ e)) ^ (s.1 + 1), (p : ZMod (p ^ e)) ^ (s.1 + 1) * η)
  | .strictPos s r _ b1 b2 =>
      ((p : ZMod (p ^ e)) ^ (s.1 + 1) * (if b1 then η else 1),
       (p : ZMod (p ^ e)) ^ (r.1 + 1) * (if b2 then η else 1))

private lemma card_oddClass (e : ℕ) (he : 1 ≤ e) :
    Nat.card (OddClass e) = 2 * e ^ 2 + 2 := by
  let Sstrict : Finset (Fin (e - 1) × Fin (e - 1)) :=
    Finset.univ.filter fun p => p.1.1 < p.2.1
  -- Biject `OddClass e` with an explicit finite sum type to compute `Nat.card` cleanly
  let T :=
    Unit ⊕
    (Fin e × Bool) ⊕
    Unit ⊕
    (Fin (e - 1) × Bool) ⊕
    (Fin (e - 1) × Bool) ⊕
    (Subtype (fun p : Fin (e - 1) × Fin (e - 1) => p.1.1 < p.2.1) × Bool × Bool)
  let f : OddClass e ≃ T :=
    { toFun := fun
        | .zero => Sum.inl ()
        | .bZero s b => Sum.inr (Sum.inl (s, b))
        | .unitBoth => Sum.inr (Sum.inr (Sum.inl ()))
        | .sZero r b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))
        | .diagPos s b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, b)))))
        | .strictPos s r h b1 b2 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨(s, r), h⟩, b1, b2)))))
      invFun := fun
        | Sum.inl () => .zero
        | Sum.inr (Sum.inl (s, b)) => .bZero s b
        | Sum.inr (Sum.inr (Sum.inl ())) => .unitBoth
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))) => .sZero r b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (s, b))))) => .diagPos s b
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (⟨(s, r), h⟩, b1, b2))))) => .strictPos s r h b1 b2
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun x => by
        rcases x with ⟨⟩ | ⟨s, b⟩ | ⟨⟩ | ⟨r, b⟩ | ⟨s, b⟩ | ⟨⟨⟨s, r⟩, h⟩, b1, b2⟩ <;> rfl }
  rw [Nat.card_congr f]
  have hS : Nat.card (Subtype (fun p : Fin (e - 1) × Fin (e - 1) => p.1.1 < p.2.1)) =
      (e - 1) * (e - 2) / 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsum : (Finset.univ.filter fun p : Fin (e - 1) × Fin (e - 1) => p.1.1 < p.2.1).card * 2 =
        (e - 1) * (e - 2) := by
      let A := Finset.univ.filter fun p : Fin (e - 1) × Fin (e - 1) => p.1.1 < p.2.1
      let B := Finset.univ.filter fun p : Fin (e - 1) × Fin (e - 1) => p.2.1 < p.1.1
      let D := Finset.univ.filter fun p : Fin (e - 1) × Fin (e - 1) => p.1.1 = p.2.1
      have hAB : B.card = A.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
      have hD : D.card = e - 1 := by
        have : D = Finset.univ.image (fun i : Fin (e - 1) => (i, i)) := by
          ext ⟨i, j⟩; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun h => ⟨i, Prod.ext rfl (Fin.ext h)⟩, fun ⟨k, hk⟩ => by
            have h1 := congrArg Prod.fst hk; have h2 := congrArg Prod.snd hk; subst h1; subst h2; rfl⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
          Finset.card_univ, Fintype.card_fin]
      have hdisj1 : Disjoint A B := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A, B, Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint (A ∪ B) D := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [A, B, D, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
      have hunion : (A ∪ B) ∪ D = Finset.univ := by
        ext p; simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hAB, hD,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      change A.card * 2 = (e - 1) * (e - 2)
      cases e with
      | zero => omega
      | succ e' =>
        cases e' with
        | zero => omega
        | succ e'' =>
          have hsq' : (e'' + 1) * (e'' + 1) = (e'' + 1) * e'' + (e'' + 1) := by ring
          simp only [Nat.add_sub_cancel, show e'' + 1 + 1 - 2 = e'' by omega] at htot ⊢
          omega
    omega
  have heven : 2 ∣ (e - 1) * (e - 2) := by
    rcases Nat.even_or_odd (e - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (e - 2), by rw [ht]; ring⟩
    · cases h : e - 1 with
      | zero => simp
      | succ m =>
        have hm : e - 2 = m := by omega
        rw [hm]
        have hme : Even m := by rw [h] at ht; exact ⟨t, by omega⟩
        rcases hme with ⟨k, hk⟩
        exact ⟨(m + 1) * k, by rw [hk]; ring⟩
  simp only [T, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_fin, Fintype.card_bool]
  rw [show Fintype.card { p : Fin (e - 1) × Fin (e - 1) // p.1.1 < p.2.1 } =
      (e - 1) * (e - 2) / 2 by rw [← Nat.card_eq_fintype_card, hS]]
  rcases heven with ⟨q, hq⟩
  have hdiv : (e - 1) * (e - 2) / 2 = q := by omega
  rw [hdiv]
  have hquad : 2 * q = (e - 1) * (e - 2) := hq.symm
  cases e with
  | zero => omega
  | succ e' =>
    cases e' with
    | zero =>
      simp at hquad; omega
    | succ e'' =>
      simp only [Nat.add_sub_cancel, show e'' + 1 + 1 - 2 = e'' by omega] at hquad ⊢
      nlinarith

/-- Helper: every unit in `ZMod (p ^ e)` (`p` odd) equals `t^2` or `η * t^2` for some unit `t`. -/
private lemma unit_eq_sq_or_eta_sq {p e : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e)
    {η : ZMod (p ^ e)} (hηu : IsUnit η) (hηnsq : ¬ IsSquare (modPHom p e he η))
    {u : ZMod (p ^ e)} (hu : IsUnit u) :
    (∃ t : ZMod (p ^ e), IsUnit t ∧ u = t ^ 2) ∨
    (∃ t : ZMod (p ^ e), IsUnit t ∧ u = η * t ^ 2) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hsq : IsSquare (modPHom p e he u)
  · left
    obtain ⟨t, ht⟩ := hensel_sqrt_odd_prime_pow hp hp2 e he u hu hsq
    have htu : IsUnit t := by
      rw [isUnit_zmod_prime_pow_iff hp he]
      intro h0
      have : modPHom p e he u = 0 := by rw [ht, map_mul, h0, mul_zero]
      exact (isUnit_zmod_prime_pow_iff hp he u).mp hu this
    exact ⟨t, htu, by rw [sq, ht]⟩
  · right
    rcases hηu with ⟨ηu, hηu_eq⟩
    let w : ZMod (p ^ e) := u * (ηu⁻¹ : (ZMod (p ^ e))ˣ)
    have hwu : IsUnit w := hu.mul (Units.isUnit ηu⁻¹)
    have hfw : modPHom p e he w = modPHom p e he u * (modPHom p e he η)⁻¹ := by
      have hηne : modPHom p e he η ≠ 0 := (isUnit_zmod_prime_pow_iff hp he η).mp ⟨ηu, hηu_eq⟩
      apply mul_right_cancel₀ hηne
      rw [mul_assoc, inv_mul_cancel₀ hηne, mul_one, ← map_mul]
      congr 1; dsimp only [w]; rw [mul_assoc, ← hηu_eq, Units.inv_mul, mul_one]
    have hwsq : IsSquare (modPHom p e he w) := by
      rw [hfw]
      exact nonsquare_div_nonsquare_isSquare hp hp2
        ((isUnit_zmod_prime_pow_iff hp he u).mp hu)
        ((isUnit_zmod_prime_pow_iff hp he η).mp ⟨ηu, hηu_eq⟩) hsq hηnsq
    obtain ⟨t, ht⟩ := hensel_sqrt_odd_prime_pow hp hp2 e he w hwu hwsq
    have htu : IsUnit t := by
      rw [isUnit_zmod_prime_pow_iff hp he]
      intro h0
      have : modPHom p e he w = 0 := by rw [ht, map_mul, h0, mul_zero]
      exact (isUnit_zmod_prime_pow_iff hp he w).mp hwu this
    refine ⟨t, htu, ?_⟩
    calc u = η * w := by dsimp only [w]; rw [mul_comm u, ← mul_assoc, ← hηu_eq, Units.mul_inv, one_mul]
      _ = η * t ^ 2 := by rw [sq, ht]

/-- **Odd prime power theorem (`[GMO18]`)**: For every odd prime `p` and `e ≥ 1`,
`N(p ^ e) = 2 * e ^ 2 + 2`. -/
theorem thm_odd_prime_pow_proof
    (p e : ℕ) (hp : Nat.Prime p) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    N (p ^ e) = 2 * e ^ 2 + 2 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨η0, hη0_ne, hη0_nsq⟩ := exists_nonsquare_zmod_prime hp hp2
  let η : ZMod (p ^ e) := (η0.val : ZMod (p ^ e))
  have hη_mod : modPHom p e he η = η0 := by
    simp only [η, modPHom, map_natCast, ZMod.natCast_zmod_val]
  have hηu : IsUnit η := by rw [isUnit_zmod_prime_pow_iff hp he, hη_mod]; exact hη0_ne
  have hηnsq : ¬ IsSquare (modPHom p e he η) := by rw [hη_mod]; exact hη0_nsq
  -- Map `OddClass e → Quotient (quatSetoid (p ^ e))` via `oddClassRep` and prove it is bijective!
  let Φ : OddClass e → Quotient (quatSetoid (p ^ e)) :=
    fun c => Quotient.mk (quatSetoid (p ^ e)) (oddClassRep p e η c)
  have hquot_iff : ∀ a b c d : ZMod (p ^ e),
      (quatSetoid (p ^ e)).r (c, d) (a, b) ↔ Isometric a b c d := fun a b c d =>
    isometry_criterion_prime_pow hp he (fun h => absurd h hp2) a b c d
  -- 1) Surjectivity of Φ
  have hsurj : Function.Surjective Φ := by
    intro q
    refine Quotient.inductionOn q fun ⟨a, b⟩ => ?_
    -- Reduce to ordered valuations `s ≤ r`
    have hordered : ∃ a' b' : ZMod (p ^ e), Isometric a' b' a b ∧ valP p e a' ≤ valP p e b' := by
      by_cases hle : valP p e a ≤ valP p e b
      · exact ⟨a, b, Isometric.refl a b, hle⟩
      · exact ⟨b, a, isometric_swap b a, by omega⟩
    obtain ⟨a', b', hab', hsr⟩ := hordered
    set s := valP p e a'
    set r := valP p e b'
    have hre : r ≤ e := valP_le p e hp he b'
    obtain ⟨u, hu, ha'_eq0⟩ := exists_pow_mul_unit hp he a'
    obtain ⟨v, hv, hb'_eq0⟩ := exists_pow_mul_unit hp he b'
    have ha'_eq : a' = (p : ZMod (p ^ e)) ^ s * u := ha'_eq0
    have hb'_eq : b' = (p : ZMod (p ^ e)) ^ r * v := hb'_eq0
    suffices hcls : ∃ c : OddClass e, Isometric (oddClassRep p e η c).1 (oddClassRep p e η c).2 a' b' by
      obtain ⟨c, hc⟩ := hcls
      refine ⟨c, Quotient.sound ?_⟩
      exact (hquot_iff _ _ _ _).mpr (hc.trans hab').symm
    by_cases hre_eq : r = e
    · have hb0 : b' = 0 := (valP_eq_e_iff hp he b').mp hre_eq
      by_cases hse_eq : s = e
      · have ha0 : a' = 0 := (valP_eq_e_iff hp he a').mp hse_eq
        exact ⟨.zero, by rw [ha0, hb0]; exact Isometric.refl 0 0⟩
      · have hslt : s < e := by omega
        rcases unit_eq_sq_or_eta_sq hp hp2 he hηu hηnsq hu with ⟨t, ht, hu_eq⟩ | ⟨t, ht, hu_eq⟩
        · refine ⟨.bZero ⟨s, hslt⟩ false, ?_⟩
          rw [ha'_eq, hb0, hu_eq]
          simpa [oddClassRep, mul_assoc] using isometric_scale ((p : ZMod (p ^ e)) ^ s) 0 ht isUnit_one
        · refine ⟨.bZero ⟨s, hslt⟩ true, ?_⟩
          rw [ha'_eq, hb0, hu_eq]
          simpa [oddClassRep, mul_assoc] using
            isometric_scale ((p : ZMod (p ^ e)) ^ s * η) 0 ht isUnit_one
    · have hrlt : r < e := by omega
      have hslt : s < e := by omega
      by_cases hs0 : s = 0
      · by_cases hr0 : r = 0
        · -- Case `s = 0, r = 0`: `a' = u, b' = v`, both units → isometric to `(1, 1)`!
          have ha'u : a' = u := by simpa [hs0] using ha'_eq
          have hb'v : b' = v := by simpa [hr0] using hb'_eq
          obtain ⟨x1, y1, hxy1⟩ := exists_rep_one_binary_prime_pow hp hp2 he hu hv
          have h1 : Isometric u v 1 (u * v) := by
            simpa using isometric_diag_same_val 1 u v x1 y1 hxy1
          have huv : IsUnit (u * v) := hu.mul hv
          obtain ⟨x2, y2, hxy2⟩ := exists_rep_one_binary_prime_pow hp hp2 he huv (huv.neg)
          have h2 : Isometric 1 (u * v) 1 1 := by
            simpa using isometric_s_zero_reduce 1 1 (u * v) x2 y2
              (by simpa using hxy2) huv
          exact ⟨.unitBoth, by rw [ha'u, hb'v]; exact (h1.trans h2).symm⟩
        · -- Case `s = 0, 1 ≤ r < e`: `a' = u, b' = p^r * v` → isometric to `(1 or η, p^r)`!
          have ha'u : a' = u := by simpa [hs0] using ha'_eq
          have hr1 : 1 ≤ r := by omega
          obtain ⟨x2, y2, hxy2⟩ := exists_rep_one_binary_prime_pow hp hp2 he hv ((hu.mul hv).neg)
          have h1 : Isometric u ((p : ZMod (p ^ e)) ^ r * v) u ((p : ZMod (p ^ e)) ^ r) :=
            isometric_s_zero_reduce u ((p : ZMod (p ^ e)) ^ r) v x2 y2 hxy2 hv
          rcases unit_eq_sq_or_eta_sq hp hp2 he hηu hηnsq hu with ⟨t, ht, hu_eq⟩ | ⟨t, ht, hu_eq⟩
          · refine ⟨.sZero ⟨r - 1, by omega⟩ false, ?_⟩
            have hr_eq : r - 1 + 1 = r := by omega
            simp only [oddClassRep, hr_eq]
            have h2 : Isometric 1 ((p : ZMod (p ^ e)) ^ r) u ((p : ZMod (p ^ e)) ^ r) := by
              rw [hu_eq]; simpa using isometric_scale 1 ((p : ZMod (p ^ e)) ^ r) ht isUnit_one
            rw [ha'u, hb'_eq]; exact h2.trans h1.symm
          · refine ⟨.sZero ⟨r - 1, by omega⟩ true, ?_⟩
            have hr_eq : r - 1 + 1 = r := by omega
            simp only [oddClassRep, hr_eq]
            have h2 : Isometric η ((p : ZMod (p ^ e)) ^ r) u ((p : ZMod (p ^ e)) ^ r) := by
              rw [hu_eq]; simpa using isometric_scale η ((p : ZMod (p ^ e)) ^ r) ht isUnit_one
            rw [ha'u, hb'_eq]; exact h2.trans h1.symm
      · have hs1 : 1 ≤ s := by omega
        by_cases hsreq : s = r
        · -- Case `1 ≤ s = r < e`: `a' = p^s u, b' = p^s v` → isometric to `(p^s, p^s)` or `(p^s, p^s η)`!
          obtain ⟨x1, y1, hxy1⟩ := exists_rep_one_binary_prime_pow hp hp2 he hu hv
          have h1 : Isometric ((p : ZMod (p ^ e)) ^ s * u) ((p : ZMod (p ^ e)) ^ s * v)
              ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * (u * v)) :=
            isometric_diag_same_val ((p : ZMod (p ^ e)) ^ s) u v x1 y1 hxy1
          rcases unit_eq_sq_or_eta_sq hp hp2 he hηu hηnsq (hu.mul hv) with ⟨t, ht, huv_eq⟩ | ⟨t, ht, huv_eq⟩
          · refine ⟨.diagPos ⟨s - 1, by omega⟩ false, ?_⟩
            have hs_eq : s - 1 + 1 = s := by omega
            simp only [oddClassRep, hs_eq]
            have h2 : Isometric ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s)
                ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * (u * v)) := by
              rw [huv_eq]
              simpa [mul_assoc] using isometric_scale ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s) isUnit_one ht
            rw [ha'_eq, hb'_eq, ← hsreq]; exact h2.trans h1.symm
          · refine ⟨.diagPos ⟨s - 1, by omega⟩ true, ?_⟩
            have hs_eq : s - 1 + 1 = s := by omega
            simp only [oddClassRep, hs_eq]
            have h2 : Isometric ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * η)
                ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * (u * v)) := by
              rw [huv_eq]
              simpa [mul_assoc] using
                isometric_scale ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ s * η) isUnit_one ht
            rw [ha'_eq, hb'_eq, ← hsreq]; exact h2.trans h1.symm
        · -- Case `1 ≤ s < r < e`: reduce `u` and `v` independently!
          have hs_lt_r : s < r := by omega
          rcases unit_eq_sq_or_eta_sq hp hp2 he hηu hηnsq hu with ⟨t1, ht1, hu_eq⟩ | ⟨t1, ht1, hu_eq⟩ <;>
          rcases unit_eq_sq_or_eta_sq hp hp2 he hηu hηnsq hv with ⟨t2, ht2, hv_eq⟩ | ⟨t2, ht2, hv_eq⟩
          · refine ⟨.strictPos ⟨s - 1, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp only; omega) false false, ?_⟩
            simp only [oddClassRep, show s - 1 + 1 = s by omega, show r - 1 + 1 = r by omega,
              Bool.false_eq_true, ↓reduceIte, mul_one]
            rw [ha'_eq, hb'_eq, hu_eq, hv_eq]
            simpa [mul_assoc] using
              isometric_scale ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ r) ht1 ht2
          · refine ⟨.strictPos ⟨s - 1, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp only; omega) false true, ?_⟩
            simp only [oddClassRep, show s - 1 + 1 = s by omega, show r - 1 + 1 = r by omega,
              Bool.false_eq_true, ↓reduceIte, mul_one]
            rw [ha'_eq, hb'_eq, hu_eq, hv_eq]
            simpa [mul_assoc] using
              isometric_scale ((p : ZMod (p ^ e)) ^ s) ((p : ZMod (p ^ e)) ^ r * η) ht1 ht2
          · refine ⟨.strictPos ⟨s - 1, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp only; omega) true false, ?_⟩
            simp only [oddClassRep, show s - 1 + 1 = s by omega, show r - 1 + 1 = r by omega,
              Bool.false_eq_true, ↓reduceIte, mul_one]
            rw [ha'_eq, hb'_eq, hu_eq, hv_eq]
            simpa [mul_assoc] using
              isometric_scale ((p : ZMod (p ^ e)) ^ s * η) ((p : ZMod (p ^ e)) ^ r) ht1 ht2
          · refine ⟨.strictPos ⟨s - 1, by omega⟩ ⟨r - 1, by omega⟩ (by dsimp only; omega) true true, ?_⟩
            simp only [oddClassRep, show s - 1 + 1 = s by omega, show r - 1 + 1 = r by omega,
              ↓reduceIte]
            rw [ha'_eq, hb'_eq, hu_eq, hv_eq]
            simpa [mul_assoc] using
              isometric_scale ((p : ZMod (p ^ e)) ^ s * η) ((p : ZMod (p ^ e)) ^ r * η) ht1 ht2
  -- 2) Injectivity of Φ
  have hrep_vals : ∀ c : OddClass e,
      let rep := oddClassRep p e η c
      valP p e rep.1 ≤ valP p e rep.2 ∧
      (valP p e rep.1, valP p e rep.2) =
        match c with
        | .zero => (e, e)
        | .bZero s _ => (s.1, e)
        | .unitBoth => (0, 0)
        | .sZero r _ => (0, r.1 + 1)
        | .diagPos s _ => (s.1 + 1, s.1 + 1)
        | .strictPos s r _ _ _ => (s.1 + 1, r.1 + 1) := by
    intro c
    have hv1 : ∀ k ≤ e, valP p e ((p : ZMod (p ^ e)) ^ k) = k := fun k hk => by
      simpa using valP_pow_mul_unit hp he k hk isUnit_one
    have hvη : ∀ k ≤ e, valP p e ((p : ZMod (p ^ e)) ^ k * η) = k := fun k hk =>
      valP_pow_mul_unit hp he k hk hηu
    have hv_one : valP p e (1 : ZMod (p ^ e)) = 0 := by simpa using hv1 0 (Nat.zero_le e)
    have hv_eta : valP p e η = 0 := by simpa using hvη 0 (Nat.zero_le e)
    cases c with
    | zero => simp [oddClassRep, valP_zero]
    | bZero s b =>
      cases b <;> simp [oddClassRep, valP_zero, hv1 s.1 (by omega), hvη s.1 (by omega)]
    | unitBoth => simp [oddClassRep, hv_one]
    | sZero r b =>
      cases b <;> simp [oddClassRep, hv_one, hv_eta, hv1 (r.1 + 1) (by omega)]
    | diagPos s b =>
      cases b <;> simp [oddClassRep, hv1 (s.1 + 1) (by omega), hvη (s.1 + 1) (by omega)]
    | strictPos s r h b1 b2 =>
      cases b1 <;> cases b2 <;>
        simp [oddClassRep, hv1 (s.1 + 1) (by omega), hvη (s.1 + 1) (by omega),
          hv1 (r.1 + 1) (by omega), hvη (r.1 + 1) (by omega)] <;> omega
  have hinj : Function.Injective Φ := by
    intro c1 c2 hEq
    have hiso : Isometric (oddClassRep p e η c2).1 (oddClassRep p e η c2).2
        (oddClassRep p e η c1).1 (oddClassRep p e η c1).2 :=
      (hquot_iff _ _ _ _).mp (Quotient.exact hEq)
    have hv1 := hrep_vals c1
    have hv2 := hrep_vals c2
    have hveq := valP_eq_of_isometric_odd hp hp2 he hv2.1 hv1.1 hiso
    have hpair : (valP p e (oddClassRep p e η c1).1, valP p e (oddClassRep p e η c1).2) =
        (valP p e (oddClassRep p e η c2).1, valP p e (oddClassRep p e η c2).2) :=
      Prod.ext hveq.1.symm hveq.2.symm
    rw [hv1.2, hv2.2] at hpair
    have h1sq : IsSquare (modPHom p e he 1) := ⟨1, by simp⟩
    cases c1 <;> cases c2 <;> simp only [Prod.mk.injEq] at hpair
    all_goals try omega
    all_goals try rfl
    · -- bZero vs bZero
      rename_i s1 b1 s2 b2
      have hs : s1 = s2 := Fin.ext hpair.1
      subst hs
      cases b1 <;> cases b2 <;> try rfl
      · exfalso
        have h := leading_unit_isSquare_inv hp hp2 he s1.2 hηu isUnit_one
          (by rw [valP_zero]; exact s1.2) (by rw [valP_zero]; exact s1.2)
          (by simpa [oddClassRep] using hiso)
        exact hηnsq (h.mpr h1sq)
      · exfalso
        have h := leading_unit_isSquare_inv hp hp2 he s1.2 isUnit_one hηu
          (by rw [valP_zero]; exact s1.2) (by rw [valP_zero]; exact s1.2)
          (by simpa [oddClassRep] using hiso)
        exact hηnsq (h.mp h1sq)
    · -- sZero vs sZero
      rename_i r1 b1 r2 b2
      have hr : r1 = r2 := Fin.ext (by omega)
      subst hr
      cases b1 <;> cases b2 <;> try rfl
      · exfalso
        have h := leading_unit_isSquare_inv hp hp2 he (s := 0) (by omega) hηu isUnit_one
          (by rw [show valP p e ((p : ZMod (p ^ e)) ^ (r1.1 + 1)) = r1.1 + 1 by
            simpa using valP_pow_mul_unit hp he (r1.1 + 1) (by omega) isUnit_one]; omega)
          (by rw [show valP p e ((p : ZMod (p ^ e)) ^ (r1.1 + 1)) = r1.1 + 1 by
            simpa using valP_pow_mul_unit hp he (r1.1 + 1) (by omega) isUnit_one]; omega)
          (by simpa [oddClassRep] using hiso)
        exact hηnsq (h.mpr h1sq)
      · exfalso
        have h := leading_unit_isSquare_inv hp hp2 he (s := 0) (by omega) isUnit_one hηu
          (by rw [show valP p e ((p : ZMod (p ^ e)) ^ (r1.1 + 1)) = r1.1 + 1 by
            simpa using valP_pow_mul_unit hp he (r1.1 + 1) (by omega) isUnit_one]; omega)
          (by rw [show valP p e ((p : ZMod (p ^ e)) ^ (r1.1 + 1)) = r1.1 + 1 by
            simpa using valP_pow_mul_unit hp he (r1.1 + 1) (by omega) isUnit_one]; omega)
          (by simpa [oddClassRep] using hiso)
        exact hηnsq (h.mp h1sq)
    · -- diagPos vs diagPos
      rename_i s1 b1 s2 b2
      have hs : s1 = s2 := Fin.ext (by omega)
      subst hs
      cases b1 <;> cases b2 <;> try rfl
      · exfalso
        exact diag_odd_not_isometric hp hp2 he (s := s1.1 + 1) (by omega) (by omega) hηu hηnsq
          (by simpa [oddClassRep] using hiso.symm)
      · exfalso
        exact diag_odd_not_isometric hp hp2 he (s := s1.1 + 1) (by omega) (by omega) hηu hηnsq
          (by simpa [oddClassRep] using hiso)
    · -- strictPos vs strictPos
      rename_i s1 r1 h1' b11 b12 s2 r2 h2' b21 b22
      have hs : s1 = s2 := Fin.ext (by omega)
      have hr : r1 = r2 := Fin.ext (by omega)
      subst hs; subst hr
      have hv_r : ∀ b : Bool,
          valP p e (if b then (p : ZMod (p ^ e)) ^ (r1.1 + 1) * η else (p : ZMod (p ^ e)) ^ (r1.1 + 1)) =
            r1.1 + 1 := fun b => by
        cases b
        · simpa using valP_pow_mul_unit hp he (r1.1 + 1) (by omega) isUnit_one
        · exact valP_pow_mul_unit hp he (r1.1 + 1) (by omega) hηu
      have hv_s : ∀ b : Bool,
          valP p e (if b then (p : ZMod (p ^ e)) ^ (s1.1 + 1) * η else (p : ZMod (p ^ e)) ^ (s1.1 + 1)) =
            s1.1 + 1 := fun b => by
        cases b
        · simpa using valP_pow_mul_unit hp he (s1.1 + 1) (by omega) isUnit_one
        · exact valP_pow_mul_unit hp he (s1.1 + 1) (by omega) hηu
      have hb1 : b11 = b21 := by
        cases b11 <;> cases b21 <;> try rfl
        · exfalso
          have h := leading_unit_isSquare_inv hp hp2 he (s := s1.1 + 1) (by omega) hηu isUnit_one
            (by rw [hv_r b22]; omega) (by rw [hv_r b12]; omega)
            (by simpa [oddClassRep] using hiso)
          exact hηnsq (h.mpr h1sq)
        · exfalso
          have h := leading_unit_isSquare_inv hp hp2 he (s := s1.1 + 1) (by omega) isUnit_one hηu
            (by rw [hv_r b22]; omega) (by rw [hv_r b12]; omega)
            (by simpa [oddClassRep] using hiso)
          exact hηnsq (h.mp h1sq)
      subst hb1
      have hb2 : b12 = b22 := by
        cases b12 <;> cases b22 <;> try rfl
        · exfalso
          have h := second_unit_isSquare_inv hp hp2 he (s := s1.1 + 1) (r := r1.1 + 1)
            (by omega) (by omega) (by omega)
            (hv_s b11) (hv_s b11) hηu isUnit_one (by simpa [oddClassRep] using hiso)
          exact hηnsq (h.mpr h1sq)
        · exfalso
          have h := second_unit_isSquare_inv hp hp2 he (s := s1.1 + 1) (r := r1.1 + 1)
            (by omega) (by omega) (by omega)
            (hv_s b11) (hv_s b11) isUnit_one hηu (by simpa [oddClassRep] using hiso)
          exact hηnsq (h.mp h1sq)
      subst hb2
      rfl
  unfold N
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hinj, hsurj⟩), card_oddClass e he]

end QuaternionRingsZn

end
