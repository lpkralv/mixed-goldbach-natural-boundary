import GoldbachBoundaries.Phi2.Proof.M2Explicit

/-!
# A4-13, M3 base: the pair summability used by the M3 and M4 fills

`summable_norm_pair` is a real lemma of M3 (`PHI2-PLAN.md` §3) that the fills of `integral_zeroSum_sq`,
`tendsto_eta_cauchyT` and `pairAtom_eq_two_tsum` use, so it sits here, before them; `M3Radial` imports those fills.
Statement and proof unchanged from the skeleton.
-/

noncomputable section

open Complex Filter Topology Set Metric MeasureTheory Asymptotics

namespace GoldbachBoundaries.Phi2Proof

open GoldbachBoundaries GoldbachBoundaries.Paper2

/-- **`∑_{(ρ,ρ')} |a_ρ a_ρ'| < ∞`** (RH, (Z2)): the product of two absolutely summable families.
Real proof from `summable_norm_zeroCoef` and Mathlib's `Summable.mul_norm`. -/
theorem summable_norm_pair (hRH : RiemannHypothesis) (hZ2 : Z2) :
    Summable (fun p : NontrivialZeros × NontrivialZeros => ‖zeroCoef p.1 * zeroCoef p.2‖) :=
  Summable.mul_norm (f := fun ρ : NontrivialZeros => zeroCoef (ρ : ℂ))
    (g := fun ρ : NontrivialZeros => zeroCoef (ρ : ℂ)) (summable_norm_zeroCoef hRH hZ2)
    (summable_norm_zeroCoef hRH hZ2)

end GoldbachBoundaries.Phi2Proof
