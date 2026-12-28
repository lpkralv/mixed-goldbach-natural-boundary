module

public import GoldbachBoundaries.ResidueClass.MixedWeights
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # Gaussian integrality of the mixed character coefficients modulo five -/

@[expose] public noncomputable section

open Complex

namespace GoldbachBoundaries.ResidueClass

private theorem exists_gaussian_of_pow_four_eq_one {z : ℂ} (hz : z ^ 4 = 1) :
    ∃ w : GaussianInt, (w : ℂ) = z := by
  have hfac : (z - 1) * (z + 1) * (z - I) * (z + I) = 0 := by
    calc
      (z - 1) * (z + 1) * (z - I) * (z + I) = (z ^ 2 - 1) * (z ^ 2 - I ^ 2) := by ring
      _ = 0 := by rw [I_sq]; linear_combination hz
  rcases mul_eq_zero.mp hfac with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact ⟨1, by simpa using (sub_eq_zero.mp h).symm⟩
      · exact ⟨-1, by rw [eq_neg_of_add_eq_zero_left h]; simp⟩
    · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def', sub_eq_zero.mp h]⟩
  · exact ⟨⟨0, -1⟩, by
      rw [eq_neg_of_add_eq_zero_left h]
      simp [GaussianInt.toComplex_def']⟩

private theorem character_inv_pow_four (χ : DirichletCharacter ℂ 5) {a : ZMod 5}
    (ha : IsUnit a) : χ a⁻¹ ^ 4 = 1 := by
  let u := ha.unit⁻¹
  have hc : Fintype.card (ZMod 5)ˣ = 4 := by
    rw [ZMod.card_units_eq_totient]
    decide
  have hu : u ^ 4 = 1 := by simpa only [hc] using (pow_card_eq_one (x := u))
  have hval : (u : ZMod 5) = a⁻¹ := by
    change (↑(ha.unit⁻¹) : ZMod 5) = a⁻¹
    rw [← ZMod.inv_coe_unit, ha.unit_spec]
  rw [← hval, ← map_pow, ← Units.val_pow_eq_pow_val, hu]
  simp

/-- Every ordinate weight of a reduced class modulo five is a Gaussian integer. -/
theorem exists_gaussian_classOrdinateWeight {a : ZMod 5} (ha : IsUnit a) (t : ℝ) :
    ∃ w : GaussianInt, (w : ℂ) = classOrdinateWeight a t := by
  classical
  choose g hg using fun χ : DirichletCharacter ℂ 5 ↦
    exists_gaussian_of_pow_four_eq_one (character_inv_pow_four χ ha)
  refine ⟨∑ χ : DirichletCharacter ℂ 5, g χ * (primitiveMult χ (criticalPoint t) : GaussianInt), ?_⟩
  simp only [map_sum, map_mul, map_natCast, classOrdinateWeight, ← hg]

/-- Both orderings of a distinct pair give a single Gaussian-integer coefficient. -/
theorem exists_gaussian_symmetrizedClassOrdinateWeight {a b : ZMod 5}
    (ha : IsUnit a) (hb : IsUnit b) (t t' : ℝ) :
    ∃ w : GaussianInt, (w : ℂ) =
      classOrdinateWeight a t * classOrdinateWeight b t' +
      classOrdinateWeight a t' * classOrdinateWeight b t := by
  obtain ⟨w₁, hw₁⟩ := exists_gaussian_classOrdinateWeight ha t
  obtain ⟨w₂, hw₂⟩ := exists_gaussian_classOrdinateWeight hb t'
  obtain ⟨w₃, hw₃⟩ := exists_gaussian_classOrdinateWeight ha t'
  obtain ⟨w₄, hw₄⟩ := exists_gaussian_classOrdinateWeight hb t
  exact ⟨w₁ * w₂ + w₃ * w₄, by
    rw [GaussianInt.toComplex_add, GaussianInt.toComplex_mul, GaussianInt.toComplex_mul,
      hw₁, hw₂, hw₃, hw₄]⟩

/-- The complex embedding of a nonzero Gaussian integer has modulus at least one. -/
theorem one_le_norm_gaussian_toComplex {w : GaussianInt} (hw : w ≠ 0) : 1 ≤ ‖(w : ℂ)‖ := by
  have hw' : (1 : ℤ) ≤ w.norm := GaussianInt.norm_pos.mpr hw
  have hsq : (1 : ℝ) ≤ ‖(w : ℂ)‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm]
    exact_mod_cast hw'
  nlinarith [norm_nonneg (w : ℂ)]

end GoldbachBoundaries.ResidueClass
