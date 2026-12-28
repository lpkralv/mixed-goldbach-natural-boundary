module

public import GoldbachBoundaries.ResidueClass.MixedCauchy
public import GoldbachBoundaries.Paper2.M5.Fill.noMeromorphicExtensionAt_of_line_blowup

/-! # Natural boundaries from dense nonzero weighted atoms -/

@[expose] public noncomputable section

open Complex Filter Set Topology

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

/-- A holomorphic correction across the boundary does not alter the weighted normal limits. -/
theorem tendsto_radial_weightedCauchy_add (coefficient : OrdinatePair q → ℂ)
    (hsum : Summable fun p ↦ ‖coefficient p‖) {H : ℂ → ℂ} {δ : ℝ} (hδ : δ < 1)
    (hH : DifferentiableOn ℂ H (halfPlane δ)) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) *
      (weightedCauchy coefficient (1 + τ * I + η) + H (1 + τ * I + η)))
      (𝓝[>] 0) (𝓝 (weightedAtom coefficient τ)) := by
  let z : ℂ := 1 + (τ : ℂ) * I
  have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdir : Tendsto (fun η : ℝ ↦ z + (η : ℂ)) (𝓝[>] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add hη
  have hz : z ∈ halfPlane δ := by change δ < z.re; simpa [z]
  have hcont := (hH.analyticAt ((isOpen_halfPlane _).mem_nhds hz)).continuousAt
  have h := (tendsto_radial_weightedCauchy coefficient hsum τ).add
    (hη.mul (hcont.tendsto.comp hdir))
  simpa only [Function.comp_apply, zero_mul, add_zero, mul_add, z] using h

/-- Dense nonzero weighted atoms obstruct meromorphic continuation through every point
of the line, even after addition of a term holomorphic across it. -/
theorem isNaturalBoundary_weightedCauchy_add (coefficient : OrdinatePair q → ℂ)
    (hsum : Summable fun p ↦ ‖coefficient p‖) {H : ℂ → ℂ} {δ : ℝ} (hδ : δ < 1)
    (hH : DifferentiableOn ℂ H (halfPlane δ))
    (hne : ∀ x ε : ℝ, 0 < ε → ∃ τ, τ ≠ x ∧ |τ - x| < ε ∧ weightedAtom coefficient τ ≠ 0) :
    IsNaturalBoundary (fun s ↦ weightedCauchy coefficient s + H s) HH lineOne := by
  intro z hz
  have hz' : z.re = 1 := hz
  have he : z = 1 + (z.im : ℂ) * I := by apply Complex.ext <;> simp [hz']
  nth_rw 1 [he]
  apply Paper2.M5.noMeromorphicExtensionAt_of_line_blowup
  · exact (differentiableOn_weightedCauchy coefficient hsum).add
      (hH.mono fun _ hs ↦ hδ.trans (show 1 < _ from hs))
  · intro ε hε
    obtain ⟨τ, hn, ht, hr⟩ := hne z.im ε hε
    exact ⟨τ, hn, ht, weightedAtom coefficient τ, hr,
      tendsto_radial_weightedCauchy_add coefficient hsum hδ hH τ⟩

end GoldbachBoundaries.ResidueClass
