module

public import GoldbachBoundaries.ResidueClass.MixedHeat
public import GoldbachBoundaries.ResidueClass.MixedContinuation

/-! # Analytic remainder for the mixed Goldbach continuation -/

@[expose] public noncomputable section

open Complex Set

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

theorem exists_norm_mixedSmallRemainder_bound (hGRH : GRH q) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal q) {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    ∃ C : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1, ‖mixedSmallRemainder a b x‖ ≤ C * x ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨A, hA, hRa⟩ := norm_classLineRemainder_le a (1 / 4)
  obtain ⟨B, hB, hRb⟩ := norm_classLineRemainder_le b (1 / 4)
  let Za := ∑' t : Ordinates q, ‖classGammaWeight a t‖
  let Zb := ∑' t : Ordinates q, ‖classGammaWeight b t‖
  have hZa : 0 ≤ Za := tsum_nonneg fun _ ↦ norm_nonneg _
  have hZb : 0 ≤ Zb := tsum_nonneg fun _ ↦ norm_nonneg _
  refine ⟨Za * B + Zb * A + A * B, fun x hx ↦ ?_⟩
  let Ra := classLineRemainder a (1 / 4) x
  let Rb := classLineRemainder b (1 / 4) x
  have hFa := smoothedAt_explicit_formula a ha hGRH hZ3 hLocal
    (δ := 1 / 4) (by norm_num) (by norm_num) hx.1
  have hFb := smoothedAt_explicit_formula b hb hGRH hZ3 hLocal
    (δ := 1 / 4) (by norm_num) (by norm_num) hx.1
  have he : mixedSmallRemainder a b x =
      -(classZeroTerm a x * Rb) + -(classZeroTerm b x * Ra) + Ra * Rb := by
    rw [mixedSmallRemainder, classResidual, classResidual, hFa, hFb]
    dsimp [Ra, Rb]
    ring
  rw [he]
  have hX : x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 4 : ℝ)) = x ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hx.1]
    norm_num
  have hXX : x ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ)) ≤ x ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_add hx.1]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num)
  have hZaB := mul_le_mul (norm_classZeroTerm_le hGRH a hx.1) (hRb x hx.1)
    (norm_nonneg _) (mul_nonneg hZa (Real.rpow_nonneg hx.1.le _))
  have hZbA := mul_le_mul (norm_classZeroTerm_le hGRH b hx.1) (hRa x hx.1)
    (norm_nonneg _) (mul_nonneg hZb (Real.rpow_nonneg hx.1.le _))
  have hAB := mul_le_mul (hRa x hx.1) (hRb x hx.1)
    (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg hx.1.le _))
  calc
    _ ≤ ‖classZeroTerm a x‖ * ‖Rb‖ + ‖classZeroTerm b x‖ * ‖Ra‖ + ‖Ra‖ * ‖Rb‖ := by
      simpa only [norm_neg, norm_mul] using
        (norm_add_le _ (Ra * Rb)).trans
          (add_le_add (norm_add_le (-(classZeroTerm a x * Rb)) (-(classZeroTerm b x * Ra))) le_rfl)
    _ ≤ (Za * x ^ (-(1 / 2 : ℝ))) * (B * x ^ (-(1 / 4 : ℝ))) +
        (Zb * x ^ (-(1 / 2 : ℝ))) * (A * x ^ (-(1 / 4 : ℝ))) +
        (A * x ^ (-(1 / 4 : ℝ))) * (B * x ^ (-(1 / 4 : ℝ))) :=
      add_le_add (add_le_add hZaB hZbA) hAB
    _ = (Za * B + Zb * A) * (x ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 4 : ℝ))) +
        A * B * (x ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ))) := by ring
    _ ≤ (Za * B + Zb * A) * x ^ (-(3 / 4 : ℝ)) + A * B * x ^ (-(3 / 4 : ℝ)) := by
      rw [hX]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hXX (mul_nonneg hA hB))
    _ = _ := by ring

theorem mixedPhi2_continues (hGRH : GRH q) (hZ3 : Paper2.Z3)
    (hLocal : LogDerivPrimitiveLocal q) {a b : ZMod q} (ha : IsUnit a) (hb : IsUnit b) :
    EqOn (mixedPhi2Continuation a b) (mixedPhi2 a b) (halfPlane 2) ∧
      MeromorphicOn (mixedPhi2Continuation a b) HH := by
  obtain ⟨C, hC⟩ := exists_norm_mixedSmallRemainder_bound hGRH hZ3 hLocal ha hb
  exact ⟨eqOn_mixedPhi2Continuation hGRH ha hb (by norm_num) hC,
    meromorphicOn_mixedPhi2Continuation hGRH (meromorphic_DAt a) (meromorphic_DAt b)
      (by norm_num) hC⟩

end GoldbachBoundaries.ResidueClass
