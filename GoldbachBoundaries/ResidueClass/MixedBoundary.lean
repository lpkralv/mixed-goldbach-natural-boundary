module

public import GoldbachBoundaries.ResidueClass.MixedModFiveBoundary
public import GoldbachBoundaries.ResidueClass.MixedHighClassWeights

/-! # The two-pair Goldbach natural-boundary theorem at arbitrary fixed modulus -/

@[expose] public noncomputable section

open Set

namespace GoldbachBoundaries.ResidueClass

/-- The Goldbach series with slots in classes 1 and b at fixed modulus q has a
natural boundary under GRH, the named classical estimates, and the local bound
of two contributing unordered representations. The Landau input uses a prime
in class b. -/
theorem mixedGoldbach_natural_boundary {q : ℕ} [NeZero q]
    (_hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal q)
    (hGap : Paper2.ZLittlewood) {b : ZMod q} (hb : IsUnit b)
    (hCount : LocalTwoPairBound 1 b) {p : ℕ} (hp : p.Prime) (_hpClass : (p : ZMod q) = b)
    (hLandau : ClassPrimeLandau b (p : ℝ)) :
    EqOn (mixedPhi2Continuation 1 b) (mixedPhi2 1 b) (halfPlane 2) ∧
      MeromorphicOn (mixedPhi2Continuation 1 b) HH ∧
      IsNaturalBoundary (mixedPhi2Continuation 1 b) HH lineOne := by
  obtain ⟨hEq, hMer⟩ := mixedPhi2_continues hGRH hZ3 hLocal isUnit_one hb
  obtain ⟨C, hC⟩ := exists_norm_mixedSmallRemainder_bound hGRH hZ3 hLocal isUnit_one hb
  refine ⟨hEq, hMer, isNaturalBoundary_mixedPhi2Continuation hGRH
    (meromorphic_DAt 1) (meromorphic_DAt b) (by norm_num) hC ?_⟩
  exact exists_nearby_nonzero_mixed_atom hGRH hGap hCount
    (fun _ hY ↦ exists_mixedOrientedContribution_add_ne_zero hGRH isUnit_one hb hY)
    (by exact_mod_cast hp.one_lt) hLandau

/-- The motivating classes 1 and 2 modulo 5, with the prime twist at 2. -/
theorem one_two_mod_five_Goldbach_boundary
    (hGRH : GRH 5) (hZ3 : Paper2.Z3) (hLocal : LogDerivPrimitiveLocal 5)
    (hGap : Paper2.ZLittlewood) (hCount : LocalTwoPairBound (1 : ZMod 5) 2)
    (hLandau : ClassPrimeLandau (2 : ZMod 5) 2) :
    EqOn (mixedPhi2Continuation (1 : ZMod 5) 2) (mixedPhi2 (1 : ZMod 5) 2) (halfPlane 2) ∧
      MeromorphicOn (mixedPhi2Continuation (1 : ZMod 5) 2) HH ∧
      IsNaturalBoundary (mixedPhi2Continuation (1 : ZMod 5) 2) HH lineOne := by
  have hUnit : IsUnit (2 : ZMod 5) := (ZMod.isUnit_iff_coprime 2 5).mpr (by decide)
  exact mixedGoldbach_natural_boundary (by decide) hGRH hZ3 hLocal hGap
    hUnit hCount Nat.prime_two rfl hLandau

end GoldbachBoundaries.ResidueClass
