module
public import Batteries.Tactic.OpenPrivate
import all GoldbachBoundaries.ResidueClass.ContourBounds
import all GoldbachBoundaries.ResidueClass.Zeros

public import GoldbachBoundaries.ResidueClass.MixedSeries
public import GoldbachBoundaries.ResidueClass.MixedWeights
public import GoldbachBoundaries.ResidueClass.ContourBounds

/-! # The analytic inputs to the mixed residue-class contour shift -/

@[expose] public noncomputable section

open Complex Set MeasureTheory

namespace GoldbachBoundaries.ResidueClass
open private hasResidue_negLogDeriv_lFunction hasResidue_negLogDeriv_lFunction_one from GoldbachBoundaries.ResidueClass.Zeros
open private norm_eulerCorrection_le from GoldbachBoundaries.ResidueClass.ContourBounds

variable {q : ℕ} [NeZero q] (a : ZMod q)

theorem meromorphic_DAt : Meromorphic (DAt a) := by
  intro s
  unfold DAt
  exact (MeromorphicAt.const _ s).fun_mul
    (MeromorphicAt.fun_sum fun χ _ ↦ (MeromorphicAt.const _ s).fun_mul
      ((meromorphic_lFunction χ).logDeriv s).fun_neg)

theorem analyticAt_DAt {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1)
    (hne : ∀ χ : DirichletCharacter ℂ q, primitiveL χ s ≠ 0) :
    AnalyticAt ℂ (DAt a) s := by
  unfold DAt
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro χ _
  have ha := analyticOnNhd_lFunction χ s hs₁
  exact analyticAt_const.mul
    (ha.deriv.div ha (fun h ↦ hne χ ((lFunction_zero_iff_primitive_zero χ hs hs₁).mp h))).neg

private theorem hasResidue_DAt_sum {s : ℂ} {c : DirichletCharacter ℂ q → ℂ}
    (h : ∀ χ : DirichletCharacter ℂ q, HasResidue (fun z ↦ -logDeriv χ.LFunction z) s (c χ)) :
    HasResidue (DAt a) s (principalWeight q * ∑ χ, χ a⁻¹ * c χ) := by
  have hsum : HasResidue (fun z ↦ ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (-logDeriv χ.LFunction z))
      s (∑ χ, χ a⁻¹ * c χ) := by
    simp only [HasResidue, Finset.mul_sum]
    exact tendsto_finsetSum _ (fun χ _ ↦ (h χ).const_mul (χ a⁻¹))
  exact hsum.const_mul _

theorem hasResidue_DAt_one (ha : IsUnit a) :
    HasResidue (DAt a) 1 (principalWeight q) := by
  classical
  have h := hasResidue_DAt_sum a (fun χ ↦ hasResidue_negLogDeriv_lFunction_one χ)
  have hinv : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a (ZMod.inv_mul_of_unit a ha)
  simpa [mul_ite, MulChar.one_apply hinv] using h

theorem hasResidue_DAt_critical (t : ℝ) :
    HasResidue (DAt a) (criticalPoint t) (-principalWeight q * classOrdinateWeight a t) := by
  have hpos : 0 < (criticalPoint t).re := by rw [criticalPoint_re]; norm_num
  have hne : criticalPoint t ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    norm_num [criticalPoint_re] at this
  convert hasResidue_DAt_sum a (fun χ ↦ hasResidue_negLogDeriv_lFunction χ hpos hne) using 1
  simp [classOrdinateWeight, mul_neg, Finset.sum_neg_distrib, neg_mul]

private theorem DAt_eq_primitive_average {s : ℂ} (hs : 0 < s.re) (hs₁ : s ≠ 1)
    (hne : ∀ χ : DirichletCharacter ℂ q, primitiveL χ s ≠ 0) :
    DAt a s = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      χ a⁻¹ * (-logDeriv (primitiveL χ) s - ∑ p ∈ q.primeFactors,
        χ.primitiveCharacter p * (p : ℂ) ^ (-s) * (Real.log p : ℂ) / eulerFactor χ p s) := by
  unfold DAt
  simp_rw [negLogDeriv_lFunction_eq _ hs hs₁ (hne _)]

/-- If a high point is at distance at least `d` from the critical points, the
same local bound holds for the average up to a bounded Euler correction. -/
private theorem exists_norm_DAt_le_of_separated {δ : ℝ} (hδ : 0 < δ)
    (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q) :
    ∃ A B E T₀ : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E ∧ 2 ≤ T₀ ∧
      ∀ (z : ℂ) (d : ℝ), 0 < d → δ ≤ z.re → z.re ≤ 2 → T₀ ≤ |z.im| →
        (∀ t ∈ Ordinates q, d ≤ ‖z - criticalPoint t‖) →
        ‖DAt a z‖ ≤ A * Real.log (2 + |z.im|) + B * Real.log (|z.im| + 4) / d + E := by
  obtain ⟨A, B, T₀, hA, hB, hT, hlog⟩ :=
    exists_norm_logDeriv_primitive_le_of_separated hGRH hZ3 hLocal
  let E : ℝ := ∑ p ∈ q.primeFactors, Real.log p / (1 - (p : ℝ) ^ (-δ))
  let K : ℝ := ‖(q.totient : ℂ)⁻¹‖ * Fintype.card (DirichletCharacter ℂ q)
  have hE : 0 ≤ E := (norm_nonneg _).trans (norm_eulerCorrection_le hδ
    (1 : DirichletCharacter ℂ q) (show δ ≤ (δ : ℂ).re by simp))
  have hK : 0 ≤ K := by positivity
  refine ⟨K * A, K * B, K * E, T₀, mul_nonneg hK hA, mul_nonneg hK hB,
    mul_nonneg hK hE, hT, fun z d hd hz hz₂ hy hdist ↦ ?_⟩
  have hz₁ : z ≠ 1 := by
    rintro rfl
    simp at hy
    linarith
  have hpoint (χ : DirichletCharacter ℂ q) (ρ : ℂ) (hρ : ρ ∈ primitiveZeros χ) :
      d ≤ ‖z - ρ‖ := by
    have he : criticalPoint ρ.im = ρ :=
      Complex.ext (by rw [criticalPoint_re, hGRH χ ρ hρ]) (criticalPoint_im _)
    exact he ▸ hdist ρ.im (mem_Ordinates_iff.mpr ⟨χ, he.symm ▸ hρ⟩)
  have hne (χ : DirichletCharacter ℂ q) : primitiveL χ z ≠ 0 := by
    by_cases hz' : 1 ≤ z.re
    · exact primitiveL_ne_zero_of_one_le_re χ hz'
    · intro h
      have := hpoint χ z ⟨h, hδ.trans_le hz, lt_of_not_ge hz'⟩
      simp at this
      linarith
  rw [DAt_eq_primitive_average a (hδ.trans_le hz) hz₁ hne, norm_mul]
  calc
    _ ≤ ‖(q.totient : ℂ)⁻¹‖ *
        ∑ _χ : DirichletCharacter ℂ q,
          (A * Real.log (2 + |z.im|) + B * Real.log (|z.im| + 4) / d + E) := by
      gcongr
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one a⁻¹)).trans ?_
      apply (norm_sub_le _ _).trans
      rw [norm_neg]
      refine add_le_add (hlog χ z d hd (hδ.trans_le hz) hz₂ hy (hne χ) ?_)
        (norm_eulerCorrection_le hδ χ hz)
      exact fun ρ hρ _ ↦ hpoint χ ρ hρ
    _ = _ := by simp [K]; ring

/-- On the left line each critical point is separated by the real-part gap. -/
theorem analyticAt_DAt_left (hGRH : GRH q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    {z : ℂ} (hz : z.re = δ) : AnalyticAt ℂ (DAt a) z := by
  have hne : z ≠ 1 := by
    rintro rfl
    rw [one_re] at hz
    linarith
  refine analyticAt_DAt a (hz.symm ▸ hδ) hne fun χ h ↦ ?_
  have hh := hGRH χ z ⟨h, hz.symm ▸ hδ, by linarith⟩
  linarith

theorem exists_norm_DAt_left_bound (hGRH : GRH q) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ K : ℝ, ∀ y : ℝ, ‖DAt a (δ + y * I)‖ ≤ K * (1 + |y|) := by
  obtain ⟨A, B, E, T₀, hA, hB, hE, hT, hbound⟩ :=
    exists_norm_DAt_le_of_separated a hδ hGRH hZ3 hLocal
  let d : ℝ := 1 / 2 - δ
  have hd : 0 < d := sub_pos.mpr hδ'
  have hcont : Continuous (fun y : ℝ ↦ DAt a (δ + y * I)) := by
    rw [continuous_iff_continuousAt]
    exact fun y ↦ (analyticAt_DAt_left a hGRH hδ hδ' (z := δ + y * I) (by simp)).continuousAt.comp
      (f := fun u : ℝ ↦ (δ : ℂ) + u * I) (by fun_prop)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max L 0 + (2 * A + 4 * (B / d) + E), fun y ↦ ?_⟩
  by_cases hy : T₀ ≤ |y|
  · have hs := hbound ((δ : ℂ) + y * I) d hd (by simp) (by simp; linarith) (by simpa)
        (fun t _ ↦ by
          have h := abs_re_le_norm (((δ : ℂ) + y * I) - criticalPoint t)
          have hr : ((δ : ℂ) + y * I).re = δ := by simp
          rwa [sub_re, hr, criticalPoint_re, abs_of_nonpos (sub_nonpos.mpr hδ'.le), neg_sub] at h)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at hs
    have hy₀ : 0 ≤ |y| := abs_nonneg _
    have h1 : Real.log (2 + |y|) ≤ 2 * (1 + |y|) := by
      linarith [Real.log_le_self (show 0 ≤ 2 + |y| by positivity)]
    have h2 : Real.log (|y| + 4) ≤ 4 * (1 + |y|) := by
      linarith [Real.log_le_self (show 0 ≤ |y| + 4 by positivity)]
    refine hs.trans ?_
    calc
      _ ≤ A * (2 * (1 + |y|)) + B * (4 * (1 + |y|)) / d + E * (1 + |y|) := by
        gcongr
        exact le_mul_of_one_le_right hE (by linarith)
      _ = (2 * A + 4 * (B / d) + E) * (1 + |y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (le_max_right L 0)) (by positivity)
  · have hL₀ : 0 ≤ max L 0 := le_max_right _ _
    have hC₀ : 0 ≤ 2 * A + 4 * (B / d) + E := by positivity
    calc
      _ ≤ L := hL y (abs_le.mp (le_of_lt (lt_of_not_ge hy)))
      _ ≤ max L 0 := le_max_left _ _
      _ ≤ max L 0 + (2 * A + 4 * (B / d) + E) := le_add_of_nonneg_right hC₀
      _ ≤ _ := le_mul_of_one_le_right (add_nonneg hL₀ hC₀) (by linarith [abs_nonneg y])

theorem integrable_Gamma_mul_DAt_left (hGRH : GRH q) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal q) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    Integrable fun y : ℝ ↦ Gamma (δ + y * I) * DAt a (δ + y * I) := by
  obtain ⟨K, hK⟩ := exists_norm_DAt_left_bound a hGRH hZ3 hLocal hδ hδ'
  refine TIdentity.integrable_Gamma_mul_of_bound hδ ?_ hK
  rw [continuous_iff_continuousAt]
  exact fun y ↦ (analyticAt_DAt_left a hGRH hδ hδ' (z := δ + y * I) (by simp)).continuousAt.comp
    (f := fun u : ℝ ↦ (δ : ℂ) + u * I) (by fun_prop)

/-- Selected heights avoid every ordinate and bound the average on both
horizontal sides by a quadratic polynomial. -/
theorem exists_DAt_horizontal_bounds (hGRH : GRH q) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K Y₀ : ℝ, 0 ≤ K ∧ 2 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∃ H ∈ Icc Y (Y + 1),
      (∀ t ∈ Ordinates q, |t| ≠ H) ∧
      ∀ z : ℂ, δ ≤ z.re → z.re ≤ 2 → |z.im| = H → ‖DAt a z‖ ≤ K * (1 + H) ^ 2 := by
  obtain ⟨C, hC, hselect⟩ := exists_selected_height hGRH
  obtain ⟨A, B, E, T₀, hA, hB, hE, hT, hbound⟩ :=
    exists_norm_DAt_le_of_separated a hδ hGRH hZ3 hLocal
  refine ⟨2 * A + 4 * B * (2 + 6 * C) + E, T₀, by positivity, hT, fun Y hY ↦ ?_⟩
  obtain ⟨H, hH, hsep⟩ := hselect Y (hT.trans hY)
  have hH₀ : 0 ≤ H := by linarith [hH.1]
  let M := 2 + C * Real.log (Y + 6)
  have hM : 0 < M := by
    have : 0 ≤ Real.log (Y + 6) := Real.log_nonneg (by linarith)
    positivity
  have hd : 0 < 1 / M := by positivity
  have hdist (y : ℝ) (hy : |y| = H) (t : ℝ) (ht : t ∈ Ordinates q) : 1 / M ≤ |y - t| := by
    rcases (abs_eq hH₀).mp hy with rfl | rfl
    · exact (hsep t ht).1
    · exact (hsep t ht).2
  refine ⟨H, hH, fun t ht he ↦ ?_, fun z hz hz₂ hy ↦ ?_⟩
  · have := hdist t he t ht
    simp at this
    linarith
  have hb := hbound z (1 / M) hd hz hz₂ (by rw [hy]; exact hY.trans hH.1)
    (fun t ht ↦ (hdist z.im hy t ht).trans (by
      simpa [sub_im, criticalPoint_im] using abs_im_le_norm (z - criticalPoint t)))
  rw [hy, div_eq_mul_inv _ (1 / M), one_div, inv_inv] at hb
  have h1 : Real.log (2 + H) ≤ 2 * (1 + H) := by
    linarith [Real.log_le_self (show 0 ≤ 2 + H by positivity)]
  have h2 : Real.log (H + 4) ≤ 4 * (1 + H) := by
    linarith [Real.log_le_self (show 0 ≤ H + 4 by positivity)]
  have h3 : Real.log (Y + 6) ≤ 6 * (1 + H) := by
    linarith [Real.log_le_self (show 0 ≤ Y + 6 by linarith), hH.1]
  have hM' : M ≤ (2 + 6 * C) * (1 + H) := by
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left h3 hC]
  have hsq : 1 + H ≤ (1 + H) ^ 2 := by nlinarith
  have hsq' : 1 ≤ (1 + H) ^ 2 := by linarith
  calc
    _ ≤ A * Real.log (2 + H) + B * Real.log (H + 4) * M + E := hb
    _ ≤ A * (2 * (1 + H)) + B * (4 * (1 + H)) * ((2 + 6 * C) * (1 + H)) + E := by gcongr
    _ = (2 * A) * (1 + H) + (4 * B * (2 + 6 * C)) * (1 + H) ^ 2 + E * 1 := by ring
    _ ≤ _ := by rw [add_mul, add_mul]; gcongr

/-- The Dirichlet series majorizes the character average on its initial half-plane. -/
theorem norm_DAt_le_of_re {c : ℝ} (ha : IsUnit a) (hc : 1 < c) {z : ℂ} (hz : z.re = c) :
    ‖DAt a z‖ ≤ ∑' n, ‖LSeries.term (fun k ↦ (mangoldtAt a k : ℂ)) (c : ℂ) n‖ := by
  rw [DAt_eq_lSeries a ha (hz ▸ hc), LSeries]
  refine (norm_tsum_le_tsum_norm (lSeriesSummable_mangoldtAt a (hz ▸ hc)).norm).trans_eq ?_
  exact tsum_congr fun n ↦ by simp [LSeries.norm_term_eq, hz]

theorem integrable_Gamma_mul_DAt_right {c : ℝ} (ha : IsUnit a) (hc : 1 < c) :
    Integrable fun y : ℝ ↦ Gamma (c + y * I) * DAt a (c + y * I) := by
  let K := ∑' n, ‖LSeries.term (fun k ↦ (mangoldtAt a k : ℂ)) (c : ℂ) n‖
  refine TIdentity.integrable_Gamma_mul_of_bound (by linarith) ?_ (K := K) fun y ↦ ?_
  · rw [continuous_iff_continuousAt]
    intro y
    have hr : ((c : ℂ) + y * I).re = c := by simp
    exact (analyticAt_DAt a (by rw [hr]; linarith) (fun h ↦ by
      rw [h, one_re] at hr; linarith) (fun χ ↦ primitiveL_ne_zero_of_one_le_re χ
        (by rw [hr]; exact hc.le))).continuousAt.comp (f := fun y : ℝ ↦ (c : ℂ) + y * I)
          (by fun_prop)
  · exact (norm_DAt_le_of_re a ha hc (by simp)).trans
      (le_mul_of_one_le_right (tsum_nonneg (fun _ ↦ norm_nonneg _)) (by simp))

/-- The inverse Mellin kernel; the Gamma factor supplies vertical decay. -/
def inverseKernelAt (x : ℝ) (z : ℂ) : ℂ :=
  (x : ℂ) ^ (-z) * (Gamma z * DAt a z)

/-- On an initial vertical line the inverse Mellin integral equals the smoothed sum. -/
theorem smoothedAt_eq_verticalIntegral {c x : ℝ} (ha : IsUnit a) (hc : 1 < c) (hx : 0 < x) :
    (smoothedAt a x : ℂ) = VerticalIntegral' (inverseKernelAt a x) c := by
  have hmel (y : ℝ) : mellin (fun x ↦ (smoothedAt a x : ℂ)) (c + y * I) =
      Gamma (c + y * I) * DAt a (c + y * I) :=
    (mellin_smoothedAt a ha (by simpa using hc)).2
  have hconv : MellinConvergent (fun x ↦ (smoothedAt a x : ℂ)) (c : ℂ) :=
    (mellin_smoothedAt a ha (by simpa using hc)).1
  have hvi : VerticalIntegrable (mellin (fun x ↦ (smoothedAt a x : ℂ))) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_Gamma_mul_DAt_right a ha hc
  have hcont : ContinuousAt (fun x ↦ (smoothedAt a x : ℂ)) x :=
    continuous_ofReal.continuousAt.comp ((continuousOn_smoothedAt a).continuousAt (Ioi_mem_nhds hx))
  rw [← mellinInv_mellin_eq c _ hx hconv hvi hcont, mellinInv, VerticalIntegral', VerticalIntegral]
  simp_rw [hmel, inverseKernelAt, smul_eq_mul, Complex.real_smul]
  rw [← mul_assoc]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  push_cast
  ring_nf
  exact mul_inv_cancel₀ hpi

end GoldbachBoundaries.ResidueClass
