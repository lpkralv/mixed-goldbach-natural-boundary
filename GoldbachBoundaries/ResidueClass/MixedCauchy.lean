module

public import GoldbachBoundaries.ResidueClass.RadialLimit

@[expose] public noncomputable section
open Complex Filter Set MeasureTheory Metric Topology
namespace GoldbachBoundaries.ResidueClass
variable {q : ℕ} [NeZero q]

/-- The double Cauchy series with an arbitrary coefficient for each pair. -/
def weightedCauchy (coefficient : OrdinatePair q → ℂ) (s : ℂ) : ℂ :=
  ∑' p, coefficient p / (s - pairPoint q p)

theorem differentiableOn_weightedCauchy (coefficient : OrdinatePair q → ℂ)
    (hsum : Summable fun p ↦ ‖coefficient p‖) :
    DifferentiableOn ℂ (weightedCauchy coefficient) HH := by
  intro s hs
  have hs' : 1 < s.re := hs
  let d : ℝ := (s.re - 1) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hb (p : OrdinatePair q) (z : ℂ) (hz : z ∈ halfPlane (1 + d)) :
      d ≤ ‖z - pairPoint q p‖ := by
    have h := re_le_norm (z - pairPoint q p)
    rw [sub_re, pairPoint_re] at h
    change 1 + d < z.re at hz
    linarith
  have hdif : DifferentiableOn ℂ (weightedCauchy coefficient) (halfPlane (1 + d)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (hsum.div_const d)
    · intro p z hz
      have hne : z - pairPoint q p ≠ 0 := norm_pos_iff.mp (hd.trans_le (hb p z hz))
      exact (differentiableWithinAt_const _).div (differentiableWithinAt_id.sub_const _) hne
    · exact isOpen_halfPlane _
    · intro p z hz
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hb p z hz)
  exact (hdif.differentiableAt ((isOpen_halfPlane _).mem_nhds
    (show s ∈ halfPlane (1 + d) by change 1 + d < s.re; dsimp [d]; linarith))).differentiableWithinAt

/-- The combined coefficient at an exact ordinate sum. -/
def weightedAtom (coefficient : OrdinatePair q → ℂ) (τ : ℝ) : ℂ :=
  ∑' p : pairFibre q τ, coefficient p.1

theorem tendsto_radial_weightedCauchy (coefficient : OrdinatePair q → ℂ)
    (hsum : Summable fun p ↦ ‖coefficient p‖) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) * weightedCauchy coefficient (1 + τ * I + η))
      (𝓝[>] 0) (𝓝 (weightedAtom coefficient τ)) := by
  classical
  let z : ℂ := 1 + (τ : ℂ) * I
  let F (η : ℝ) (p : OrdinatePair q) := (η : ℂ) * (coefficient p / (z + η - pairPoint q p))
  let L (p : OrdinatePair q) := if p ∈ pairFibre q τ then coefficient p else 0
  have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim (p : OrdinatePair q) :
      Tendsto (fun η : ℝ ↦ F η p) (𝓝[>] 0) (𝓝 (L p)) := by
    by_cases hp : p ∈ pairFibre q τ
    · have he : pairPoint q p = z := (pairPoint_eq_iff p τ).mpr hp
      have hev : (fun η : ℝ ↦ F η p) =ᶠ[𝓝[>] 0] fun _ ↦ coefficient p := by
        filter_upwards [self_mem_nhdsWithin] with η hpos
        dsimp [F]
        rw [he, add_sub_cancel_left]
        exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr (ne_of_gt hpos))
      simpa only [L, ite_eq_left hp] using tendsto_const_nhds.congr' hev.symm
    · have hn : z - pairPoint q p ≠ 0 :=
        sub_ne_zero.mpr fun he ↦ hp ((pairPoint_eq_iff p τ).mp he.symm)
      have hd : Tendsto (fun η : ℝ ↦ z + η - pairPoint q p) (𝓝[>] 0)
          (𝓝 (z - pairPoint q p)) := by
        simpa using ((tendsto_const_nhds (x := z)).add hη).sub_const (pairPoint q p)
      simpa only [F, L, ite_eq_right hp, zero_mul, Pi.div_apply] using
        hη.mul ((tendsto_const_nhds (x := coefficient p)).div hd hn)
  have hbound : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ p, ‖F η p‖ ≤ ‖coefficient p‖ := by
    filter_upwards [self_mem_nhdsWithin] with η hη' p
    have hη₀ : 0 < η := hη'
    have hnorm : η ≤ ‖z + (η : ℂ) - pairPoint q p‖ := by
      have h := re_le_norm (z + (η : ℂ) - pairPoint q p)
      simpa [z] using h
    have hp : 0 < ‖z + (η : ℂ) - pairPoint q p‖ := hη₀.trans_le hnorm
    dsimp [F]
    rw [norm_mul, norm_div, norm_real, Real.norm_of_nonneg hη₀.le,
      mul_div_assoc', div_le_iff₀ hp]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hnorm (norm_nonneg (coefficient p))
  have h := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  have hL : (∑' p, L p) = weightedAtom coefficient τ :=
    (tsum_subtype (pairFibre q τ) (coefficient)).symm
  rw [hL] at h
  simpa only [F, weightedCauchy, z, tsum_mul_left] using h

end GoldbachBoundaries.ResidueClass
