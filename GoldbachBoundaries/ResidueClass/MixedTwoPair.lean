module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! # Cancellation between two phase terms -/

open Complex ComplexConjugate

public section

namespace GoldbachBoundaries.ResidueClass

/-- Cancellation of two terms forces their coefficient phase quotient to be the
negative of the reverse phase quotient of the two unit factors. -/
theorem coefficient_product_of_two_terms_cancel {d₁ d₂ u v : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hc : (a : ℂ) * d₁ * u + (b : ℂ) * d₂ * v = 0) :
    d₁ * conj d₂ = -(↑(‖d₁‖ * ‖d₂‖) : ℂ) * (v * conj u) := by
  have hc' : (a : ℂ) * d₁ * u = -((b : ℂ) * d₂ * v) :=
    eq_neg_of_add_eq_zero_left hc
  have hnorm : a * ‖d₁‖ = b * ‖d₂‖ := by
    simpa only [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos ha,
      abs_of_pos hb, hu, hv, mul_one] using congrArg norm hc'
  have hunit : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hnorm₂ : d₂ * conj d₂ = (↑(‖d₂‖ ^ 2) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hscale : (a : ℂ) * ↑(‖d₁‖ * ‖d₂‖) = (b : ℂ) * ↑(‖d₂‖ ^ 2) := by
    exact_mod_cast (show a * (‖d₁‖ * ‖d₂‖) = b * ‖d₂‖ ^ 2 by
      rw [← mul_assoc, hnorm]
      ring)
  apply mul_left_cancel₀ (show (a : ℂ) ≠ 0 by exact_mod_cast ha.ne')
  calc
    (a : ℂ) * (d₁ * conj d₂) =
        ((a : ℂ) * d₁ * u) * conj d₂ * conj u := by
      calc
        _ = ((a : ℂ) * (d₁ * conj d₂)) * (u * conj u) := by rw [hunit, mul_one]
        _ = _ := by ring
    _ = -((b : ℂ) * (d₂ * conj d₂)) * (v * conj u) := by rw [hc']; ring
    _ = (a : ℂ) * (-(↑(‖d₁‖ * ‖d₂‖) : ℂ) * (v * conj u)) := by
      rw [hnorm₂, ← hscale]
      ring

/-- A nonzero phase difference below the arithmetic lower bound rules out
cancellation, provided the lower bound applies whenever the coefficient
product has a nonzero imaginary part. -/
theorem two_weighted_phase_terms_ne_zero {d₁ d₂ u v : ℂ} {a b δ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hphase : (v * conj u).im ≠ 0)
    (hsmall : |(v * conj u).im| < δ)
    (hsep : (d₁ * conj d₂).im ≠ 0 →
      δ ≤ |(d₁ * conj d₂).im| / (‖d₁‖ * ‖d₂‖)) :
    (a : ℂ) * d₁ * u + (b : ℂ) * d₂ * v ≠ 0 := by
  intro hc
  have him : (d₁ * conj d₂).im = -(‖d₁‖ * ‖d₂‖) * (v * conj u).im := by
    rw [coefficient_product_of_two_terms_cancel ha hb hu hv hc, Complex.mul_im]
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero, zero_mul, add_zero]
  have hp : 0 < ‖d₁‖ * ‖d₂‖ := mul_pos (norm_pos_iff.mpr hd₁) (norm_pos_iff.mpr hd₂)
  have hn : (d₁ * conj d₂).im ≠ 0 := by
    rw [him]
    exact mul_ne_zero (neg_ne_zero.mpr hp.ne') hphase
  have hs := hsep hn
  rw [him, abs_mul, abs_neg, abs_of_pos hp] at hs
  have he :
      ((‖d₁‖ * ‖d₂‖) * |(v * conj u).im|) / (‖d₁‖ * ‖d₂‖) =
        |(v * conj u).im| := by
    field_simp
  rw [he] at hs
  exact (not_lt_of_ge hs) hsmall

/-- For Gaussian integers, the unnormalized imaginary part is an integer,
so its absolute value is at least one whenever it is nonzero. -/
theorem one_le_abs_im_of_gaussian_product {d₁ d₂ : GaussianInt}
    (hne : ((d₁ : ℂ) * conj (d₂ : ℂ)).im ≠ 0) :
    1 ≤ |((d₁ : ℂ) * conj (d₂ : ℂ)).im| := by
  let z : GaussianInt := d₁ * star d₂
  have hz : (↑(z.im) : ℝ) = ((d₁ : ℂ) * conj (d₂ : ℂ)).im := by
    rw [GaussianInt.intCast_im]
    change ((↑(d₁ * star d₂) : ℂ)).im = _
    rw [GaussianInt.toComplex_mul, GaussianInt.toComplex_star]
  have hz' : z.im ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hz
    exact hne hz.symm
  rw [← hz]
  exact_mod_cast Int.one_le_abs hz'

/-- Specialization of the phase test with the Gaussian-integer spacing bound. -/
theorem two_gaussian_weighted_phase_terms_ne_zero {d₁ d₂ : GaussianInt}
    {u v : ℂ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hphase : (v * conj u).im ≠ 0)
    (hsmall : |(v * conj u).im| < 1 / (‖(d₁ : ℂ)‖ * ‖(d₂ : ℂ)‖)) :
    (a : ℂ) * d₁ * u + (b : ℂ) * d₂ * v ≠ 0 := by
  have h₁ : (d₁ : ℂ) ≠ 0 := fun h => hd₁ (GaussianInt.toComplex_eq_zero.mp h)
  have h₂ : (d₂ : ℂ) ≠ 0 := fun h => hd₂ (GaussianInt.toComplex_eq_zero.mp h)
  apply two_weighted_phase_terms_ne_zero ha hb h₁ h₂ hu hv hphase hsmall
  intro h
  exact div_le_div_of_nonneg_right (one_le_abs_im_of_gaussian_product h) (by positivity)

end GoldbachBoundaries.ResidueClass
