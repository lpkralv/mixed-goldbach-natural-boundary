module

public import GoldbachBoundaries.ResidueClass.MixedWeights
public import GoldbachBoundaries.ResidueClass.MixedDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Orienting pairs in a mixed Goldbach atom -/

@[expose] public noncomputable section

open Set

namespace GoldbachBoundaries.ResidueClass

variable {q : ℕ} [NeZero q]

/-- One orientation of the pairs with distinct ordinates in the fibre. -/
abbrev OrientedPair (q : ℕ) [NeZero q] (τ : ℝ) :=
  {p : pairFibre q τ // (p.val.1 : ℝ) < (p.val.2 : ℝ)}

private def swapFibre {τ : ℝ} (p : pairFibre q τ) : pairFibre q τ :=
  ⟨p.val.swap, by simpa [pairFibre, add_comm] using p.property⟩

@[simp] private theorem swapFibre_swapFibre {τ : ℝ} (p : pairFibre q τ) :
    swapFibre (swapFibre p) = p := by
  cases p
  rfl

/-- A fibre without a diagonal has two ordered copies of its strictly oriented pairs. -/
private def orientedPairEquiv {τ : ℝ}
    (hNoDiag : ∀ p : pairFibre q τ, (p.val.1 : ℝ) ≠ (p.val.2 : ℝ)) :
    OrientedPair q τ ⊕ OrientedPair q τ ≃ pairFibre q τ where
  toFun := Sum.elim Subtype.val (swapFibre ∘ Subtype.val)
  invFun p :=
    if h : (p.val.1 : ℝ) < (p.val.2 : ℝ) then Sum.inl ⟨p, h⟩
    else Sum.inr ⟨swapFibre p, (lt_of_le_of_ne (le_of_not_gt h) (hNoDiag p).symm)⟩
  left_inv p := by
    cases p with
    | inl p =>
      dsimp only [Sum.elim]
      rw [dite_eq_left p.property]
    | inr p =>
      have hp : (p.val.val.1 : ℝ) < (p.val.val.2 : ℝ) := p.property
      have hn : ¬ ((swapFibre p.val).val.1 : ℝ) < ((swapFibre p.val).val.2 : ℝ) :=
        not_lt_of_ge hp.le
      dsimp only [Sum.elim, Function.comp]
      rw [dite_eq_right hn]
      apply congrArg Sum.inr
      exact Subtype.ext (swapFibre_swapFibre p.val)
  right_inv p := by
    by_cases h : (p.val.1 : ℝ) < (p.val.2 : ℝ)
    · simp only [dite_eq_left h]
      rfl
    · simp only [dite_eq_right h]
      exact swapFibre_swapFibre p

/-- The two ordered weights of one unordered pair, summed together. -/
def orientedContribution {τ : ℝ} (coefficient : OrdinatePair q → ℂ)
    (p : OrientedPair q τ) : ℂ :=
  coefficient p.val.val + coefficient p.val.val.swap

/-- The oriented weights are absolutely summable whenever the ordered weights are. -/
theorem summable_norm_orientedContribution {τ : ℝ} (coefficient : OrdinatePair q → ℂ)
    (hAbs : Summable fun p ↦ ‖coefficient p‖) :
    Summable fun p : OrientedPair q τ ↦ ‖orientedContribution coefficient p‖ := by
  have h₁ : Summable (fun p : OrientedPair q τ ↦ ‖coefficient p.val.val‖) :=
    hAbs.comp_injective (Subtype.val_injective.comp Subtype.val_injective)
  have h₂ : Summable (fun p : OrientedPair q τ ↦ ‖coefficient p.val.val.swap‖) :=
    hAbs.comp_injective (Prod.swap_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
  exact (h₁.add h₂).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ norm_add_le (coefficient p.val.val) (coefficient p.val.val.swap))

set_option maxHeartbeats 500000 in
theorem weightedAtom_eq_tsum_orientedContribution {τ : ℝ} (coefficient : OrdinatePair q → ℂ)
    (hAbs : Summable fun p ↦ ‖coefficient p‖)
    (hNoDiag : ∀ p : pairFibre q τ, (p.val.1 : ℝ) ≠ (p.val.2 : ℝ)) :
    weightedAtom coefficient τ =
      ∑' p : OrientedPair q τ, orientedContribution coefficient p := by
  let e := orientedPairEquiv hNoDiag
  let f : OrientedPair q τ ⊕ OrientedPair q τ → ℂ := fun p ↦ coefficient (e p).val
  have hf : Summable f := (hAbs.of_norm.subtype (pairFibre q τ)).comp_injective e.injective
  have h₁ : Summable (fun p : OrientedPair q τ ↦ f (Sum.inl p)) :=
    hf.comp_injective Sum.inl_injective
  have h₂ : Summable (fun p : OrientedPair q τ ↦ f (Sum.inr p)) :=
    hf.comp_injective Sum.inr_injective
  calc
    weightedAtom coefficient τ = ∑' p, f p := (e.tsum_eq (fun p ↦ coefficient p.val)).symm
    _ = (∑' p, f (Sum.inl p)) + (∑' p, f (Sum.inr p)) := h₁.tsum_sum h₂
    _ = ∑' p : OrientedPair q τ, orientedContribution coefficient p := by
      rw [← h₁.tsum_add h₂]
      rfl

/-- If at most two oriented terms survive, pairwise noncancellation detects every term. -/
theorem orientedContribution_eq_zero_of_weightedAtom_eq_zero {τ : ℝ}
    (coefficient : OrdinatePair q → ℂ) (hAbs : Summable fun p ↦ ‖coefficient p‖)
    (hNoDiag : ∀ p : pairFibre q τ, (p.val.1 : ℝ) ≠ (p.val.2 : ℝ))
    (hTwo : ∀ i j k : OrientedPair q τ,
      orientedContribution coefficient i ≠ 0 → orientedContribution coefficient j ≠ 0 →
      orientedContribution coefficient k ≠ 0 → j ≠ i → k = i ∨ k = j)
    (hNoCancel : ∀ i j : OrientedPair q τ, j ≠ i →
      orientedContribution coefficient i ≠ 0 → orientedContribution coefficient j ≠ 0 →
      orientedContribution coefficient i + orientedContribution coefficient j ≠ 0)
    (hAtom : weightedAtom coefficient τ = 0) (i : OrientedPair q τ) :
    orientedContribution coefficient i = 0 := by
  by_contra hi
  have hn := tsum_ne_zero_of_at_most_two_contributions hi (fun j k ↦ hTwo i j k hi)
    (fun j hji hj ↦ hNoCancel i j hji hi hj)
  rw [← weightedAtom_eq_tsum_orientedContribution coefficient hAbs hNoDiag] at hn
  exact hn hAtom

/-- An oriented mixed-class term in the atom. -/
abbrev mixedOrientedContribution {τ : ℝ} (a b : ZMod q) (p : OrientedPair q τ) : ℂ :=
  orientedContribution (mixedPairWeight a b) p

end GoldbachBoundaries.ResidueClass
