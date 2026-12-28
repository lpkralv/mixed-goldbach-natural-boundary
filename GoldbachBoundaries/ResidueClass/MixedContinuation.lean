module

public import GoldbachBoundaries.ResidueClass.BinaryContinuation
public import GoldbachBoundaries.ResidueClass.MixedSeries
public import GoldbachBoundaries.ResidueClass.MixedWeights
public import GoldbachBoundaries.ResidueClass.WeightedBoundary
public import GoldbachBoundaries.PhiR.Proof.M3Boundary

/-! # Mixed binary Mellin decomposition -/

@[expose] public noncomputable section

open Complex Filter Set MeasureTheory

namespace GoldbachBoundaries.ResidueClass

open TIdentity (integral_Ioc_cpow_of_neg_one_lt integrableOn_Ioc_cpow_of_neg_one_lt
  differentiableOn_integral_Ioc_cpow differentiable_integral_Ioi_cpow ofReal_cpow_add_one)

variable {q : ℕ} [NeZero q]

def classResidual (a : ZMod q) (x : ℝ) : ℂ :=
  (smoothedAt a x : ℂ) - principalWeight q / (x : ℂ)

omit [NeZero q] in
theorem continuousOn_classResidual (a : ZMod q) : ContinuousOn (classResidual a) (Ioi 0) :=
  (continuous_ofReal.comp_continuousOn (continuousOn_smoothedAt a)).sub
    (continuousOn_const.div continuous_ofReal.continuousOn
      (fun _ hx ↦ ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp hx))))

def mixedSmallRemainder (a b : ZMod q) (x : ℝ) : ℂ :=
  classResidual a x * classResidual b x - classZeroTerm a x * classZeroTerm b x

theorem mixedSmallRemainder_meas (a b : ZMod q) :
    AEStronglyMeasurable (mixedSmallRemainder a b) (volume.restrict (Ioc 0 1)) :=
  ((((continuousOn_classResidual a).mul (continuousOn_classResidual b)).mono
    Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc).sub
    ((aestronglyMeasurable_classZeroTerm a).mul (aestronglyMeasurable_classZeroTerm b))

def mixedW (a b : ZMod q) (s : ℂ) : ℂ :=
  principalWeight q * (Gamma (s - 1) * DAt a (s - 1) + Gamma (s - 1) * DAt b (s - 1)) -
    principalWeight q ^ 2 / (s - 2)

def classTail (a : ZMod q) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (smoothedAt a x : ℂ) * (x : ℂ) ^ (s - 1)

def mixedTail (a b : ZMod q) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ) * (x : ℂ) ^ (s - 1)

def mixedHolomorphicCorrection (a b : ZMod q) (s : ℂ) : ℂ :=
  (∫ x in Ioc (0 : ℝ) 1, mixedSmallRemainder a b x * (x : ℂ) ^ (s - 1)) +
    mixedTail a b s - principalWeight q * (classTail a (s - 1) + classTail b (s - 1))

omit [NeZero q] in
theorem differentiable_classTail (a : ZMod q) : Differentiable ℂ (classTail a) := by
  obtain ⟨C, hC, h⟩ := exists_smoothedAt_le_exp a
  apply differentiable_integral_Ioi_cpow (C := C)
  · exact (continuous_ofReal.comp_continuousOn ((continuousOn_smoothedAt a).mono
      (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable measurableSet_Ioi
  · intro x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (smoothedAt_nonneg a x)]
    exact h x (le_of_lt hx)

omit [NeZero q] in
theorem differentiable_mixedTail (a b : ZMod q) : Differentiable ℂ (mixedTail a b) := by
  obtain ⟨A, hA, ha⟩ := exists_smoothedAt_le_exp a
  obtain ⟨B, hB, hb⟩ := exists_smoothedAt_le_exp b
  apply differentiable_integral_Ioi_cpow (C := A * B)
  · exact ((continuous_ofReal.comp_continuousOn ((continuousOn_smoothedAt a).mono
        (Ioi_subset_Ioi zero_le_one))).mul
      (continuous_ofReal.comp_continuousOn ((continuousOn_smoothedAt b).mono
        (Ioi_subset_Ioi zero_le_one)))).aestronglyMeasurable measurableSet_Ioi
  · intro x hx
    have hx₁ : 1 ≤ x := le_of_lt hx
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smoothedAt_nonneg _ x)]
    calc
      _ ≤ (A * Real.exp (-x)) * (B * Real.exp (-x)) :=
        mul_le_mul (ha x hx₁) (hb x hx₁) (smoothedAt_nonneg b _) (by positivity)
      _ = A * B * Real.exp (-x) * Real.exp (-x) := by ring
      _ ≤ A * B * Real.exp (-x) * 1 := by gcongr
      _ = _ := mul_one _

theorem differentiableOn_mixedHolomorphicCorrection (a b : ZMod q) {δ C : ℝ}
    (hC : ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-δ)) :
    DifferentiableOn ℂ (mixedHolomorphicCorrection a b) (halfPlane δ) := by
  have hsmall := differentiableOn_integral_Ioc_cpow (mixedSmallRemainder_meas a b) hC
  have htail : Differentiable ℂ (fun s ↦ principalWeight q *
      (classTail a (s - 1) + classTail b (s - 1))) :=
    (((differentiable_classTail a).add (differentiable_classTail b)).comp
      (differentiable_id.sub_const _)).const_mul _
  exact (hsmall.add (differentiable_mixedTail a b).differentiableOn).sub htail.differentiableOn

/-- Mixed analogue of the class-one Mellin decomposition. The only small-axis
input is the bound on the remainder after removing the two principal terms
and the product of the zero sums. -/
theorem Gamma_mul_mixedPhi2_eq (hGRH : GRH q) {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) {δ C : ℝ} (hδ : δ < 1)
    (hC : ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-δ))
    {s : ℂ} (hs : 2 < s.re) :
    Gamma s * mixedPhi2 a b s = mixedW a b s +
      weightedCauchy (mixedPairWeight a b) s + mixedHolomorphicCorrection a b s := by
  have hs₁ : 1 < (s - 1).re := by simp; linarith
  have hI : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hJ : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hLinear (r : ZMod q) (hr : IsUnit r) :
      IntegrableOn (fun x : ℝ ↦ (smoothedAt r x : ℂ) * (x : ℂ) ^ (s - 1 - 1)) (Ioc 0 1) ∧
      (∫ x in Ioc (0 : ℝ) 1, (smoothedAt r x : ℂ) * (x : ℂ) ^ (s - 1 - 1)) =
        Gamma (s - 1) * DAt r (s - 1) - classTail r (s - 1) := by
    obtain ⟨hF, hv⟩ := mellin_smoothedAt r hr hs₁
    have hi : IntegrableOn (fun x : ℝ ↦ (smoothedAt r x : ℂ) * (x : ℂ) ^ (s - 1 - 1)) (Ioi 0) := by
      simpa only [MellinConvergent, smul_eq_mul, mul_comm] using hF
    have hv' : (∫ x in Ioi (0 : ℝ), (smoothedAt r x : ℂ) * (x : ℂ) ^ (s - 1 - 1)) =
        Gamma (s - 1) * DAt r (s - 1) := by
      simpa only [mellin, smul_eq_mul, mul_comm] using hv
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hi.mono_set hI) (hi.mono_set hJ)] at hv'
    exact ⟨hi.mono_set hI, eq_sub_of_add_eq hv'⟩
  obtain ⟨hA, hAV⟩ := hLinear a ha
  obtain ⟨hB, hBV⟩ := hLinear b hb
  obtain ⟨hFs, hFsV⟩ := mellin_smoothedAt_mul a b hs
  have hFs' : IntegrableOn (fun x : ℝ ↦
      (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
    simpa only [MellinConvergent, smul_eq_mul, mul_comm] using hFs
  have hFsV' : (∫ x in Ioi (0 : ℝ),
      (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ) * (x : ℂ) ^ (s - 1)) = Gamma s * mixedPhi2 a b s := by
    simpa only [mellin, smul_eq_mul, mul_comm] using hFsV
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 from zero_le_one),
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hFs'.mono_set hI) (hFs'.mono_set hJ)] at hFsV'
  obtain ⟨hZ, hZV⟩ := integral_classZeroTerm_mul hGRH a b (show 1 < s.re by linarith)
  have hR := Phi2Proof.C_integrableOn_mellin (mixedSmallRemainder_meas a b) hC
    (s := s) (by linarith)
  have hpow : -1 < (s - 3).re := by simp; linarith
  let c := principalWeight q
  have hpI (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      (smoothedAt a x : ℂ) * (smoothedAt b x : ℂ) * (x : ℂ) ^ (s - 1) =
        (classZeroTerm a x * classZeroTerm b x * (x : ℂ) ^ (s - 1) +
          mixedSmallRemainder a b x * (x : ℂ) ^ (s - 1)) +
        c * ((smoothedAt a x : ℂ) * (x : ℂ) ^ (s - 1 - 1) +
          (smoothedAt b x : ℂ) * (x : ℂ) ^ (s - 1 - 1)) -
        c^2 * (x : ℂ) ^ (s - 3) := by
    have hn : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
    have h₁ : (x : ℂ) ^ (s - 1 - 1) = (x : ℂ) ^ (s - 3) * x := by
      rw [← ofReal_cpow_add_one hx.1]
      congr 1
      ring
    have h₂ : (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (s - 3) * x * x := by
      rw [← h₁, ← ofReal_cpow_add_one hx.1]
      congr 1
      ring
    rw [h₁, h₂]
    simp only [mixedSmallRemainder, classResidual, c]
    field_simp
    ring
  have hFsmall := (hA.add hB).const_mul c
  have hPsmall := (integrableOn_Ioc_cpow_of_neg_one_lt hpow).const_mul (c ^ 2)
  have hIntegral := integral_sub ((hZ.add hR).add hFsmall) hPsmall
  simp only [Pi.add_apply] at hIntegral
  rw [setIntegral_congr_fun measurableSet_Ioc hpI, hIntegral] at hFsV'
  have hAdd₁ := integral_add (hZ.add hR) hFsmall
  have hAdd₂ := integral_add hZ hR
  have hAdd₃ := integral_add hA hB
  simp only [Pi.add_apply] at hAdd₁ hAdd₂ hAdd₃
  rw [hAdd₁, hAdd₂, integral_const_mul, integral_const_mul, hAdd₃, hAV, hBV, hZV,
    integral_Ioc_cpow_of_neg_one_lt hpow] at hFsV'
  rw [mixedW, mixedHolomorphicCorrection, ← hFsV']
  rw [show s - 3 + 1 = s - 2 by ring]
  simp only [c, mixedTail, div_eq_mul_inv]
  ring

def mixedPhi2Continuation (a b : ZMod q) (s : ℂ) : ℂ :=
  (Gamma s)⁻¹ * (mixedW a b s + weightedCauchy (mixedPairWeight a b) s +
    mixedHolomorphicCorrection a b s)

theorem meromorphic_mixedW (a b : ZMod q) (hDa : Meromorphic (DAt a))
    (hDb : Meromorphic (DAt b)) : Meromorphic (mixedW a b) := by
  intro s
  unfold mixedW
  have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) s :=
    (analyticAt_id.sub analyticAt_const)
  have hG := (PhiRProof.meromorphicAt_Gamma (s - 1)).comp_analyticAt (g := fun z : ℂ ↦ z - 1) hsub
  have hA := (hDa (s - 1)).comp_analyticAt (g := fun z : ℂ ↦ z - 1) hsub
  have hB := (hDb (s - 1)).comp_analyticAt (g := fun z : ℂ ↦ z - 1) hsub
  have hrat : MeromorphicAt (fun z : ℂ ↦ principalWeight q ^ 2 / (z - 2)) s :=
    (MeromorphicAt.const _ _).div (analyticAt_id.sub analyticAt_const).meromorphicAt
  exact ((MeromorphicAt.const _ _).mul ((hG.mul hA).add (hG.mul hB))).sub hrat

theorem eqOn_mixedPhi2Continuation (hGRH : GRH q) {a b : ZMod q}
    (ha : IsUnit a) (hb : IsUnit b) {δ C : ℝ} (hδ : δ < 1)
    (hC : ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-δ)) :
    EqOn (mixedPhi2Continuation a b) (mixedPhi2 a b) (halfPlane 2) := by
  intro s hs
  have hs' : 2 < s.re := hs
  rw [mixedPhi2Continuation, ← Gamma_mul_mixedPhi2_eq hGRH ha hb hδ hC hs', ← mul_assoc,
    inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos (by linarith)), one_mul]

theorem meromorphicOn_mixedPhi2Continuation (hGRH : GRH q) {a b : ZMod q}
    (hDa : Meromorphic (DAt a)) (hDb : Meromorphic (DAt b)) {δ C : ℝ} (hδ : δ < 1)
    (hC : ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-δ)) :
    MeromorphicOn (mixedPhi2Continuation a b) HH := by
  intro s hs
  have hs' : 1 < s.re := hs
  have hPair := (differentiableOn_weightedCauchy (mixedPairWeight a b)
    (summable_norm_mixedPairWeight hGRH a b)).analyticAt ((isOpen_halfPlane 1).mem_nhds hs)
  have hH := (differentiableOn_mixedHolomorphicCorrection a b hC).analyticAt
    ((isOpen_halfPlane δ).mem_nhds (show δ < s.re from hδ.trans hs'))
  exact (PhiRProof.analyticAt_inv_Gamma s).meromorphicAt.mul
    (((meromorphic_mixedW a b hDa hDb s).add hPair.meromorphicAt).add hH.meromorphicAt)

theorem isNaturalBoundary_mixedPhi2Continuation (hGRH : GRH q) {a b : ZMod q}
    (hDa : Meromorphic (DAt a)) (hDb : Meromorphic (DAt b)) {δ C : ℝ} (hδ : δ < 1)
    (hC : ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-δ))
    (hAtoms : ∀ x ε : ℝ, 0 < ε → ∃ τ, τ ≠ x ∧ |τ - x| < ε ∧
      weightedAtom (mixedPairWeight a b) τ ≠ 0) :
    IsNaturalBoundary (mixedPhi2Continuation a b) HH lineOne := by
  have hEq : mixedPhi2Continuation a b =ᶠ[codiscreteWithin HH] fun s ↦
      (Gamma s)⁻¹ * mixedW a b s + (Gamma s)⁻¹ *
        (weightedCauchy (mixedPairWeight a b) s + mixedHolomorphicCorrection a b s) := by
    exact Filter.Eventually.of_forall (fun s ↦ by rw [mixedPhi2Continuation]; ring)
  intro z hz
  have hz' : z.re = 1 := hz
  have hz₀ : z ∈ halfPlane 0 := by change 0 < z.re; linarith
  apply (PhiRProof.noMeromorphicExtensionAt_iff_of_eq_add_mul
    (isOpen_halfPlane 0) hz₀
    (fun s _ ↦ (PhiRProof.analyticAt_inv_Gamma s).meromorphicAt.mul
      (meromorphic_mixedW a b hDa hDb s))
    (fun s _ ↦ PhiRProof.analyticAt_inv_Gamma s)
    (fun s hs ↦ inv_ne_zero (Gamma_ne_zero_of_re_pos hs)) hEq).mpr
  exact isNaturalBoundary_weightedCauchy_add (mixedPairWeight a b)
    (summable_norm_mixedPairWeight hGRH a b) hδ
    (differentiableOn_mixedHolomorphicCorrection a b hC) hAtoms z hz

end GoldbachBoundaries.ResidueClass
