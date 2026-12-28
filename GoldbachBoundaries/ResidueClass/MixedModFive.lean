module

public import GoldbachBoundaries.ResidueClass.MixedPairs
public import GoldbachBoundaries.ResidueClass.MixedGaussian
public import GoldbachBoundaries.ResidueClass.MixedHighPair
public import GoldbachBoundaries.ResidueClass.WeightedCone
import all GoldbachBoundaries.ResidueClass.WeightedCone

/-! # Modulo-five terms in the oriented Goldbach atom -/

@[expose] public noncomputable section

open Complex Set

namespace GoldbachBoundaries.ResidueClass

open Phi2Proof
open private window_weight_le from GoldbachBoundaries.ResidueClass.WeightedCone

variable {q : ℕ} [NeZero q] {τ : ℝ}

/-- The negated lower ordinate of an oriented pair. -/
def orientedHeight (p : OrientedPair q τ) : ℝ :=
  -(p.val.val.1 : ℝ)

theorem orientedHeight_injective : Function.Injective (orientedHeight (q := q) (τ := τ)) := by
  intro p r h
  have hp : (p.val.val.1 : ℝ) + (p.val.val.2 : ℝ) = τ := p.val.property
  have hr : (r.val.val.1 : ℝ) + (r.val.val.2 : ℝ) = τ := r.val.property
  have he : (p.val.val.1 : ℝ) = (r.val.val.1 : ℝ) := neg_injective h
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext he) (Subtype.ext (by linarith))))

theorem oriented_snd_eq_height_add (p : OrientedPair q τ) :
    (p.val.val.2 : ℝ) = orientedHeight p + τ := by
  have hp : (p.val.val.1 : ℝ) + (p.val.val.2 : ℝ) = τ := p.val.property
  simp only [orientedHeight]
  linarith

/-- The class weight of both orderings, with their common Gamma factors removed. -/
def orientedClassCoefficient (a b : ZMod q) (p : OrientedPair q τ) : ℂ :=
  classOrdinateWeight a p.val.val.1 * classOrdinateWeight b p.val.val.2 +
    classOrdinateWeight a p.val.val.2 * classOrdinateWeight b p.val.val.1

theorem mixedOrientedContribution_eq (a b : ZMod q) (p : OrientedPair q τ) :
    mixedOrientedContribution a b p =
      principalWeight q ^ 2 * (orientedClassCoefficient a b p * bKer τ (orientedHeight p)) := by
  have hleft : criticalPoint (p.val.val.1 : ℝ) = 1 / 2 - (orientedHeight p : ℂ) * I := by
    simp [criticalPoint, orientedHeight, sub_eq_add_neg]
  have hright : criticalPoint (p.val.val.2 : ℝ) = 1 / 2 + ((orientedHeight p + τ : ℝ) : ℂ) * I :=
    congrArg criticalPoint (oriented_snd_eq_height_add p)
  simp only [mixedOrientedContribution, orientedContribution, mixedPairWeight, Prod.swap,
    classGammaWeight, orientedClassCoefficient, hleft, hright, bKer]
  ring

private theorem log_ordinate_le_two_log_height {u t Y : ℝ}
    (hu : 2 * Y ≤ u) (hu₄ : 4 ≤ u) (ht : |t| ≤ u + Y) :
    Real.log (|t| + 4) ≤ 2 * Real.log (u + 4) := by
  have hu₀ : 0 < u + 4 := by linarith
  have hlog := Real.log_le_log (show 0 < |t| + 4 by positivity)
    (show |t| + 4 ≤ (u + 4) ^ 2 by nlinarith [sq_nonneg u])
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- The two-order coefficient has at most squared-logarithmic growth in height. -/
theorem exists_norm_orientedClassCoefficient_le (hGRH : GRH q) (a b : ZMod q) :
    ∃ K > 0, ∀ {Y τ : ℝ}, 0 ≤ Y → |τ| ≤ Y → ∀ p : OrientedPair q τ,
      2 * Y ≤ orientedHeight p → 4 ≤ orientedHeight p →
      ‖orientedClassCoefficient a b p‖ ≤ K * Real.log (orientedHeight p + 4) ^ 2 := by
  obtain ⟨C, hC, hMass⟩ := exists_ordinate_window_mass_bound hGRH
  refine ⟨8 * (C + 1) ^ 2, by positivity, fun {Y τ} hY hτ p hu hu₄ ↦ ?_⟩
  let u := orientedHeight p
  have hu₀ : 0 ≤ u := by dsimp [u]; linarith
  have h₁ : |(p.val.val.1 : ℝ)| ≤ u + Y := by
    have he : (p.val.val.1 : ℝ) = -u := by simp [u, orientedHeight]
    rw [he, abs_neg, abs_of_nonneg hu₀]
    linarith
  have h₂ : |(p.val.val.2 : ℝ)| ≤ u + Y := by
    rw [oriented_snd_eq_height_add]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hu₀]; linarith)
  have hbnd (c : ZMod q) (t : Ordinates q) (ht : |(t : ℝ)| ≤ u + Y) :
      ‖classOrdinateWeight c t‖ ≤ 2 * (C + 1) * Real.log (u + 4) := by
    calc
      _ ≤ (ordinateWeight q t : ℝ) := norm_classOrdinateWeight_le c t
      _ ≤ C * Real.log (|(t : ℝ)| + 4) := window_weight_le hMass t
      _ ≤ C * (2 * Real.log (u + 4)) :=
        mul_le_mul_of_nonneg_left (log_ordinate_le_two_log_height hu hu₄ ht) hC
      _ ≤ _ := by
        have hlog : 0 ≤ Real.log (u + 4) := Real.log_nonneg (by linarith)
        nlinarith
  calc
    _ ≤ ‖classOrdinateWeight a p.val.val.1‖ * ‖classOrdinateWeight b p.val.val.2‖ +
        ‖classOrdinateWeight a p.val.val.2‖ * ‖classOrdinateWeight b p.val.val.1‖ := by
      simpa only [orientedClassCoefficient, norm_mul] using
        norm_add_le (classOrdinateWeight a p.val.val.1 * classOrdinateWeight b p.val.val.2)
          (classOrdinateWeight a p.val.val.2 * classOrdinateWeight b p.val.val.1)
    _ ≤ 2 * (2 * (C + 1) * Real.log (u + 4)) ^ 2 := by
      simpa only [pow_two, two_mul] using
        add_le_add
          (mul_le_mul (hbnd a _ h₁) (hbnd b _ h₂) (norm_nonneg _)
            ((norm_nonneg _).trans (hbnd a _ h₁)))
          (mul_le_mul (hbnd a _ h₂) (hbnd b _ h₁) (norm_nonneg _)
            ((norm_nonneg _).trans (hbnd a _ h₂)))
    _ = _ := by dsimp only [u]; ring

/-- Two distinct sufficiently high modulo-five contributions at a nonzero
ordinate sum cannot cancel. -/
theorem exists_mixedOrientedContribution_add_ne_zero_mod_five
    (hGRH : GRH 5) {a b : ZMod 5} (ha : IsUnit a) (hb : IsUnit b)
    {Y : ℝ} (hY : 0 < Y) :
    ∃ U : ℝ, 2 * Y ≤ U ∧ 4 ≤ U ∧ ∀ {τ : ℝ}, τ ≠ 0 → |τ| ≤ Y →
      ∀ p r : OrientedPair 5 τ, p ≠ r → U ≤ orientedHeight p → U ≤ orientedHeight r →
      mixedOrientedContribution a b p ≠ 0 → mixedOrientedContribution a b r ≠ 0 →
      mixedOrientedContribution a b p + mixedOrientedContribution a b r ≠ 0 := by
  obtain ⟨K, hK, hBound⟩ := exists_norm_orientedClassCoefficient_le hGRH a b
  obtain ⟨U, hUY, hU₄, hTest⟩ := gaussian_bKer_two_terms_ne_zero hY hK
  refine ⟨U, hUY, hU₄, ?_⟩
  intro τ hτ hwindow p r hpr hpU hrU hp hr
  have hOrdered (i j : OrientedPair 5 τ)
      (hiU : U ≤ orientedHeight i) (hij : orientedHeight i < orientedHeight j)
      (hi : mixedOrientedContribution a b i ≠ 0) (hj : mixedOrientedContribution a b j ≠ 0) :
      mixedOrientedContribution a b i + mixedOrientedContribution a b j ≠ 0 := by
    obtain ⟨d, hd⟩ := exists_gaussian_symmetrizedClassOrdinateWeight ha hb
      (i.val.val.1 : ℝ) (i.val.val.2 : ℝ)
    obtain ⟨e, he⟩ := exists_gaussian_symmetrizedClassOrdinateWeight ha hb
      (j.val.val.1 : ℝ) (j.val.val.2 : ℝ)
    change (d : ℂ) = orientedClassCoefficient a b i at hd
    change (e : ℂ) = orientedClassCoefficient a b j at he
    have hdn : d ≠ 0 := by
      intro h
      apply hi
      rw [mixedOrientedContribution_eq, ← hd, h]
      simp
    have hen : e ≠ 0 := by
      intro h
      apply hj
      rw [mixedOrientedContribution_eq, ← he, h]
      simp
    have hjU := hiU.trans hij.le
    have hdi := hBound hY.le hwindow i (hUY.trans hiU) (hU₄.trans hiU)
    have hej := hBound hY.le hwindow j (hUY.trans hjU) (hU₄.trans hjU)
    rw [← hd] at hdi
    rw [← he] at hej
    have hnonzero := hTest hτ hwindow hiU hij hdn hen
      (one_le_norm_gaussian_toComplex hdn) hdi hej
    have htot : Nat.totient 5 = 4 := by decide
    have hprincipal : principalWeight 5 ≠ 0 := by norm_num [principalWeight, htot]
    rw [mixedOrientedContribution_eq, mixedOrientedContribution_eq, ← hd, ← he, ← mul_add]
    exact mul_ne_zero (pow_ne_zero _ hprincipal) hnonzero
  rcases lt_or_gt_of_ne (fun heq ↦ hpr (orientedHeight_injective heq)) with h | h
  · exact hOrdered p r hpU h hp hr
  · rw [add_comm]
    exact hOrdered r p hrU h hr hp

end GoldbachBoundaries.ResidueClass
