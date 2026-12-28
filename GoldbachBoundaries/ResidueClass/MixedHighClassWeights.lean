module

public import GoldbachBoundaries.ResidueClass.MixedModFive
public import GoldbachBoundaries.ResidueClass.MixedHighPairGeneral
public import GoldbachBoundaries.ResidueClass.MixedCyclotomic

/-! # High oriented pairs with cyclotomic character weights -/

@[expose] public noncomputable section

open Complex ComplexConjugate
open GoldbachBoundaries.Phi2Proof (bKer)

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q] {τ : ℝ}

private theorem norm_orientedClassCoefficient_one_one (p : OrientedPair q τ) :
    ‖orientedClassCoefficient (1 : ZMod q) 1 p‖ =
      2 * (ordinateWeight q p.val.val.1 : ℝ) * (ordinateWeight q p.val.val.2 : ℝ) := by
  simp only [orientedClassCoefficient, classOrdinateWeight_one]
  rw [show (ordinateWeight q p.val.val.1 : ℂ) * (ordinateWeight q p.val.val.2 : ℂ) +
      (ordinateWeight q p.val.val.2 : ℂ) * (ordinateWeight q p.val.val.1 : ℂ) =
        (↑(2 * (ordinateWeight q p.val.val.1 : ℝ) *
          (ordinateWeight q p.val.val.2 : ℝ)) : ℂ) by push_cast; ring]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem ratio_bound {d e : ℂ} {H J K L : ℝ} {k : ℕ}
    (hK : 0 ≤ K) (hH₀ : 0 ≤ H)
    (hH : H ≤ K * L ^ 2) (hJ : J ≤ K * L ^ 2)
    (he : ‖e‖ ≤ J) (hlo : 1 ≤ ‖d‖ * H ^ k) :
    ‖e‖ ≤ (K ^ (k + 1) * L ^ (2 * (k + 1))) * ‖d‖ := by
  calc
    ‖e‖ ≤ K * L ^ 2 := he.trans hJ
    _ ≤ (K * L ^ 2) * (‖d‖ * H ^ k) := le_mul_of_one_le_right (by positivity) hlo
    _ ≤ (K * L ^ 2) * (‖d‖ * (K * L ^ 2) ^ k) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH₀ hH _) (norm_nonneg _)) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow, pow_succ]; ring

private theorem determinant_separation {d e : ℂ} {H J K L : ℝ} {k : ℕ}
    (hdn : d ≠ 0) (hen : e ≠ 0) (hK : 0 ≤ K)
    (hH : H ≤ K * L ^ 2) (hJ : J ≤ K * L ^ 2)
    (hd : ‖d‖ ≤ H) (he : ‖e‖ ≤ J)
    (hlo : 1 ≤ 2 * |(d * conj e).im| * (2 * H * J) ^ k) :
    1 ≤ ((2 * K ^ 2) ^ (k + 1) * L ^ (4 * (k + 1))) *
      (|(d * conj e).im| / (‖d‖ * ‖e‖)) := by
  let B := K * L ^ 2
  have hH₀ : 0 ≤ H := (norm_nonneg _).trans hd
  have hJ₀ : 0 ≤ J := (norm_nonneg _).trans he
  have hmul : H * J ≤ B ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hH hJ hJ₀ (by positivity : 0 ≤ B)
  have hprod : ‖d‖ * ‖e‖ ≤ B ^ 2 :=
    (mul_le_mul hd he (norm_nonneg _) hH₀).trans hmul
  have hden : 0 < ‖d‖ * ‖e‖ := mul_pos (norm_pos_iff.mpr hdn) (norm_pos_iff.mpr hen)
  have hbig : 1 ≤ 2 * |(d * conj e).im| * (2 * B ^ 2) ^ k := by
    apply hlo.trans
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_div_assoc, le_div_iff₀ hden, one_mul]
  calc
    _ ≤ B ^ 2 := hprod
    _ ≤ (2 * |(d * conj e).im| * (2 * B ^ 2) ^ k) * B ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hbig
    _ = (2 * B ^ 2) ^ (k + 1) * |(d * conj e).im| := by rw [pow_succ]; ring
    _ = _ := by
      rw [pow_mul, ← mul_pow]
      have hb : 2 * B ^ 2 = 2 * K ^ 2 * L ^ 4 := by dsimp [B]; ring
      rw [hb]

/-- Two distinct sufficiently high nonzero unordered terms at the same
nonzero frequency do not cancel at any fixed modulus. -/
theorem exists_mixedOrientedContribution_add_ne_zero
    (hGRH : GRH q) {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b)
    {Y : ℝ} (hY : 0 < Y) :
    ∃ U : ℝ, 2 * Y ≤ U ∧ 4 ≤ U ∧ ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ Y →
      ∀ p r : OrientedPair q τ, p ≠ r → U ≤ orientedHeight p → U ≤ orientedHeight r →
      mixedOrientedContribution a b p ≠ 0 → mixedOrientedContribution a b r ≠ 0 →
      mixedOrientedContribution a b p + mixedOrientedContribution a b r ≠ 0 := by
  obtain ⟨K, hK, hBound⟩ := exists_norm_orientedClassCoefficient_le hGRH (1 : ZMod q) 1
  let k := mixedCyclotomicEmbeddingCount q - 1
  obtain ⟨U, hUY, hU₄, hTest⟩ :=
    bKer_two_terms_ne_zero_of_log_bounds (2 * (k + 1)) (4 * (k + 1))
      (K := K ^ (k + 1)) (C := (2 * K ^ 2) ^ (k + 1)) hY (pow_pos hK _)
  refine ⟨U, hUY, hU₄, ?_⟩
  intro τ hτ hwindow p r hpr hpU hrU hp hr
  have hOrdered (i j : OrientedPair q τ)
      (hiU : U ≤ orientedHeight i) (hij : orientedHeight i < orientedHeight j)
      (hi : mixedOrientedContribution a b i ≠ 0) (hj : mixedOrientedContribution a b j ≠ 0) :
      mixedOrientedContribution a b i + mixedOrientedContribution a b j ≠ 0 := by
    let u := orientedHeight i
    let v := orientedHeight j
    let d := orientedClassCoefficient a b i
    let e := orientedClassCoefficient a b j
    let H := 2 * (ordinateWeight q i.val.val.1 : ℝ) * (ordinateWeight q i.val.val.2 : ℝ)
    let J := 2 * (ordinateWeight q j.val.val.1 : ℝ) * (ordinateWeight q j.val.val.2 : ℝ)
    let L := Real.log (v + 4)
    have hdn : d ≠ 0 := by
      intro hd
      exact hi (by rw [mixedOrientedContribution_eq, show orientedClassCoefficient a b i = d from rfl,
        hd, zero_mul, mul_zero])
    have hen : e ≠ 0 := by
      intro he
      exact hj (by rw [mixedOrientedContribution_eq, show orientedClassCoefficient a b j = e from rfl,
        he, zero_mul, mul_zero])
    have hjU := hiU.trans hij.le
    have hu₄ := hU₄.trans hiU
    have hv₄ := hU₄.trans hjU
    have hlogu : 0 ≤ Real.log (u + 4) := Real.log_nonneg (by change 1 ≤ orientedHeight i + 4; linarith)
    have hlogs : Real.log (u + 4) ≤ L := Real.log_le_log
      (by change 0 < orientedHeight i + 4; linarith) (by dsimp [u, v]; linarith)
    have hH : H ≤ K * L ^ 2 := by
      have h := hBound hY.le hwindow i (hUY.trans hiU) hu₄
      rw [norm_orientedClassCoefficient_one_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogu hlogs _) hK.le)
    have hJ : J ≤ K * L ^ 2 := by
      have h := hBound hY.le hwindow j (hUY.trans hjU) hv₄
      rw [norm_orientedClassCoefficient_one_one] at h
      exact h
    obtain ⟨x, _, hx, hbx⟩ := exists_cyclotomic_symmetrizedClassOrdinateWeight ha hb
      (i.val.val.1 : ℝ) (i.val.val.2 : ℝ)
    obtain ⟨y, _, hy, hby⟩ := exists_cyclotomic_symmetrizedClassOrdinateWeight ha hb
      (j.val.val.1 : ℝ) (j.val.val.2 : ℝ)
    have hd : ‖d‖ ≤ H := by
      simpa only [hx, d, orientedClassCoefficient, symmetrizedClassOrdinateWeight, H] using
        hbx (mixedCyclotomicEmbedding q)
    have he : ‖e‖ ≤ J := by
      simpa only [hy, e, orientedClassCoefficient, symmetrizedClassOrdinateWeight, J] using
        hby (mixedCyclotomicEmbedding q)
    have hlo : 1 ≤ ‖d‖ * H ^ k :=
      one_le_norm_symmetrizedClassOrdinateWeight_mul_pow ha hb
        (i.val.val.1 : ℝ) (i.val.val.2 : ℝ) hdn
    have hratio := ratio_bound hK.le ((norm_nonneg _).trans hd) hH hJ he hlo
    have hsep (him : (d * conj e).im ≠ 0) :
        1 ≤ ((2 * K ^ 2) ^ (k + 1) * L ^ (4 * (k + 1))) *
          (|(d * conj e).im| / (‖d‖ * ‖e‖)) := by
      have hn : 1 ≤ 2 * |(d * conj e).im| * (2 * H * J) ^ k :=
        one_le_abs_im_symmetrizedClassOrdinateWeight_mul_pow ha hb
          (i.val.val.1 : ℝ) (i.val.val.2 : ℝ) (j.val.val.1 : ℝ) (j.val.val.2 : ℝ) him
      exact determinant_separation hdn hen hK.le hH hJ hd he hn
    have hnonzero := hTest hτ hwindow hiU hij hdn hen hratio hsep
    have htot : Nat.totient q ≠ 0 := (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
    have hprincipal : principalWeight q ≠ 0 := inv_ne_zero (by exact_mod_cast htot)
    rw [mixedOrientedContribution_eq, mixedOrientedContribution_eq, ← mul_add]
    exact mul_ne_zero (pow_ne_zero _ hprincipal) hnonzero
  rcases lt_or_gt_of_ne (fun heq ↦ hpr (orientedHeight_injective heq)) with h | h
  · exact hOrdered p r hpU h hp hr
  · rw [add_comm]
    exact hOrdered r p hrU h hr hp

end GoldbachBoundaries.ResidueClass
