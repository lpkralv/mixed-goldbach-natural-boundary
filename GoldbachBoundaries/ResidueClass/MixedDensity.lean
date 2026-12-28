module

public import GoldbachBoundaries.ResidueClass.MixedRigidity
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Dense nonzero atoms from rigidity of the mixed ratios -/

open Complex ComplexConjugate Set

public section

namespace GoldbachBoundaries.ResidueClass

/-- A finite-support atom cannot vanish if it contains one or two nonzero
contributions and two distinct nonzero contributions cannot cancel. -/
theorem tsum_ne_zero_of_at_most_two_contributions {ι : Type*} {f : ι → ℂ}
    {i : ι} (hi : f i ≠ 0)
    (hTwo : ∀ j k : ι, f j ≠ 0 → f k ≠ 0 → j ≠ i → k = i ∨ k = j)
    (hNoCancel : ∀ j : ι, j ≠ i → f j ≠ 0 → f i + f j ≠ 0) :
    ∑' j, f j ≠ 0 := by
  classical
  by_cases hOther : ∃ j : ι, j ≠ i ∧ f j ≠ 0
  · obtain ⟨j, hji, hj⟩ := hOther
    have hs : ∑' k, f k = ∑ k ∈ ({i, j} : Finset ι), f k := by
      apply tsum_eq_sum
      intro k hk
      by_contra hk'
      rcases hTwo j k hj hk' hji with hki | hkj
      · exact hk (by simp [hki])
      · exact hk (by simp [hkj])
    rw [hs, Finset.sum_insert (by simpa using hji.symm), Finset.sum_singleton]
    exact hNoCancel j hji hj
  · have hs : ∑' j, f j = f i :=
      tsum_eq_single i (fun j hji => not_ne_iff.mp (fun hj => hOther ⟨j, hji, hj⟩))
    rw [hs]
    exact hi

/-- If an open gap in the nonzero atoms forces a pair-ratio identity on a smaller
interval, then shrinking gaps and an unbounded real part prevent such a gap. -/
theorem exists_nearby_nonzero_atom_of_ratio_rigidity {I : Set ℝ} {r atom : ℝ → ℂ}
    (hGap : ∀ ε > 0, ∃ T, ∀ x ≥ T, ∃ t ∈ I, |t - x| < ε)
    (hReal : ∀ T, ∃ t ∈ I, T ≤ t ∧ (r t).re ≠ 0)
    (hPair : ∀ L R : ℝ, L < R → (∀ τ ∈ Ioo L R, atom τ = 0) →
      ∃ L' R' U : ℝ, L < L' ∧ L' < R' ∧ R' < R ∧
        ∀ u w, u ∈ I → w ∈ I → U ≤ u → U ≤ w →
          u - w ∈ Ioo L' R' → r u = -conj (r w))
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ, τ ≠ x ∧ |τ - x| < ε ∧ atom τ ≠ 0 := by
  by_contra h
  let L := x + ε / 3
  let R := x + 2 * ε / 3
  have hLR : L < R := by dsimp [L, R]; linarith
  have hZero : ∀ τ ∈ Ioo L R, atom τ = 0 := by
    intro τ hτ
    obtain ⟨hL, hR⟩ := hτ
    dsimp [L, R] at hL hR
    by_contra hn
    exact h ⟨τ, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩, hn⟩
  obtain ⟨L', R', U, _, hLR', _, hRatio⟩ := hPair L R hLR hZero
  obtain ⟨T, hTail⟩ := eventually_re_eq_zero_of_pair_ratio hLR' hGap hRatio
  obtain ⟨t, ht, hT, hn⟩ := hReal T
  exact hn (hTail t ht hT)

end GoldbachBoundaries.ResidueClass
