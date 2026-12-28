module

public import GoldbachBoundaries.ResidueClass.MixedCauchy
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-! # Character weights for an arbitrary reduced class -/

@[expose] public noncomputable section

open Complex Set MeasureTheory

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

/-- The weighted sum of primitive zero multiplicities at a critical ordinate. -/
def classOrdinateWeight (a : ZMod q) (t : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (primitiveMult χ (criticalPoint t) : ℂ)

/-- The Gamma-weighted character coefficient, with the zero-residue minus sign outside. -/
def classGammaWeight (a : ZMod q) (t : ℝ) : ℂ :=
  principalWeight q * classOrdinateWeight a t * Gamma (criticalPoint t)

@[simp] theorem classOrdinateWeight_one (t : ℝ) :
    classOrdinateWeight (1 : ZMod q) t = (ordinateWeight q t : ℂ) := by
  simp [classOrdinateWeight, ordinateWeight, totalMult]

@[simp] theorem classGammaWeight_one (t : ℝ) :
    classGammaWeight (1 : ZMod q) t = gammaWeight q t := by
  simp [classGammaWeight, gammaWeight]

theorem norm_classOrdinateWeight_le (a : ZMod q) (t : ℝ) :
    ‖classOrdinateWeight a t‖ ≤ (ordinateWeight q t : ℝ) := by
  classical
  unfold classOrdinateWeight ordinateWeight totalMult
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ ↦ ?_)
  rw [norm_mul, Complex.norm_natCast]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (χ.norm_le_one a⁻¹) (Nat.cast_nonneg _)

theorem norm_classGammaWeight_le (a : ZMod q) (t : ℝ) :
    ‖classGammaWeight a t‖ ≤ ‖gammaWeight q t‖ := by
  simp only [classGammaWeight, gammaWeight, norm_mul, Complex.norm_natCast]
  gcongr
  exact norm_classOrdinateWeight_le a t

/-- The coefficient on an ordered ordinate pair in the mixed Cauchy transform. -/
def mixedPairWeight (a b : ZMod q) (p : OrdinatePair q) : ℂ :=
  classGammaWeight a p.1 * classGammaWeight b p.2

theorem summable_norm_mixedPairWeight (hGRH : GRH q) (a b : ZMod q) :
    Summable (fun p : OrdinatePair q ↦ ‖mixedPairWeight a b p‖) := by
  refine (summable_norm_pairWeight hGRH).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  simp only [mixedPairWeight, pairWeight, norm_mul]
  exact mul_le_mul (norm_classGammaWeight_le a p.1) (norm_classGammaWeight_le b p.2)
    (norm_nonneg _) (norm_nonneg _)

theorem summable_norm_classGammaWeight (hGRH : GRH q) (a : ZMod q) :
    Summable (fun t : Ordinates q ↦ ‖classGammaWeight a t‖) :=
  (summable_norm_gammaWeight hGRH).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun t ↦ norm_classGammaWeight_le a t)

def classZeroTerm (a : ZMod q) (x : ℝ) : ℂ :=
  ∑' t : Ordinates q, classGammaWeight a t * (x : ℂ) ^ (-criticalPoint t)

theorem summable_norm_classZeroTerm (hGRH : GRH q) (a : ZMod q) {x : ℝ} (hx : 0 < x) :
    Summable (fun t : Ordinates q ↦ ‖classGammaWeight a t * (x : ℂ) ^ (-criticalPoint t)‖) := by
  refine ((summable_norm_classGammaWeight hGRH a).mul_right (x ^ (-(1 / 2) : ℝ))).congr fun t ↦ ?_
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, criticalPoint_re]

theorem norm_classZeroTerm_le (hGRH : GRH q) (a : ZMod q) {x : ℝ} (hx : 0 < x) :
    ‖classZeroTerm a x‖ ≤ (∑' t : Ordinates q, ‖classGammaWeight a t‖) * x ^ (-(1 / 2) : ℝ) := by
  refine (norm_tsum_le_tsum_norm (summable_norm_classZeroTerm hGRH a hx)).trans_eq ?_
  simp_rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, neg_re, criticalPoint_re, tsum_mul_right]

theorem aestronglyMeasurable_classZeroTerm (a : ZMod q) :
    AEStronglyMeasurable (classZeroTerm a) (volume.restrict (Ioc 0 1)) :=
  AEStronglyMeasurable.tsum (fun t : Ordinates q ↦
    (Phi2Proof.C_cpow_meas (-criticalPoint t)).const_mul (classGammaWeight a t))

theorem integral_classZeroTerm_mul (hGRH : GRH q) (a b : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ ↦ classZeroTerm a x * classZeroTerm b x * (x : ℂ) ^ (s - 1))
      (Ioc 0 1) ∧
      (∫ x in Ioc (0 : ℝ) 1, classZeroTerm a x * classZeroTerm b x * (x : ℂ) ^ (s - 1)) =
        weightedCauchy (mixedPairWeight a b) s := by
  have h := Phi2HInf.integral_cpow_family (mixedPairWeight a b) (pairPoint q)
    (summable_norm_mixedPairWeight hGRH a b) (fun p ↦ by simp) hs
  have heq (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      classZeroTerm a x * classZeroTerm b x =
        ∑' p : OrdinatePair q, mixedPairWeight a b p * (x : ℂ) ^ (-pairPoint q p) := by
    rw [classZeroTerm, classZeroTerm,
      tsum_mul_tsum_of_summable_norm
        (summable_norm_classZeroTerm hGRH a hx.1) (summable_norm_classZeroTerm hGRH b hx.1)]
    apply tsum_congr
    intro p
    simp only [mixedPairWeight, pairPoint, neg_add]
    rw [cpow_add _ _ (ofReal_ne_zero.mpr hx.1.ne')]
    ring
  refine ⟨h.1.congr_fun (fun x hx ↦ by rw [heq x hx]) measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by rw [heq x hx]), h.2]
  rfl

end GoldbachBoundaries.ResidueClass
