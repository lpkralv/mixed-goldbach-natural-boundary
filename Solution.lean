module

public import Mathlib
import GoldbachBoundaries.ResidueClass.MixedBoundary

@[expose] public noncomputable section

open Complex Filter Topology Set Metric ComplexConjugate MeasureTheory Asymptotics
open scoped Topology Interval

set_option linter.unusedVariables false

/-!
# Natural boundaries for mixed Goldbach series with two contributing zero pairs

Fix the first summand in class 1 and the second in a unit class b.
The local bound concerns only pairs with nonzero combined weight.
The two theorems assume that bound, even for classes 1 and 2 modulo 5.
-/

namespace MixedGoldbach
/-- The open right half-plane `Re s > a`. -/
def halfPlane (a : ℝ) : Set ℂ := {s | a < s.re}
/-- The open right half-plane `Re s > 1`. -/
abbrev HH : Set ℂ := halfPlane 1
/-- The vertical line `Re s = 1`. -/
def lineOne : Set ℂ := {s | s.re = 1}
/-- The zeros of ζ in the open critical strip 0 < Re ρ < 1. -/
def NontrivialZeros : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The meromorphic order of ζ at `ρ`, with infinite order and negative orders mapped to zero.
At a nontrivial zero this gives its multiplicity. -/
def zetaMult (ρ : ℂ) : ℕ := ((meromorphicOrderAt riemannZeta ρ).untopD 0).toNat
/-- No positive-radius disc centered at `z₀` admits a meromorphic function agreeing with `F` on its overlap with `U` except on a set with no accumulation point in that overlap. -/
def NoMeromorphicExtensionAt (F : ℂ → ℂ) (U : Set ℂ) (z₀ : ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → ¬ ∃ f : ℂ → ℂ, MeromorphicOn f (ball z₀ r) ∧
    f =ᶠ[codiscreteWithin (ball z₀ r ∩ U)] F
/-- At each point of `L`, the no-disc-extension property for `F` on `U` with codiscrete agreement.
The boundary theorems supply meromorphy on `U` and identify `L` as the boundary line. -/
def IsNaturalBoundary (F : ℂ → ℂ) (U L : Set ℂ) : Prop :=
  ∀ z₀ ∈ L, NoMeromorphicExtensionAt F U z₀
/-- A uniform pointwise bound on the error in approximating `ζ′/ζ(z)` by the finite sum of
`m(ρ)/(z − ρ)` over nontrivial zeros with `|Im ρ − Im z| ≤ 1`. The error is at most
`C log |Im z|` on `−1 ≤ Re z ≤ 2`, `|Im z| ≥ 2`, at points where `ζ(z) ≠ 0`. -/
def Z3 : Prop :=
  ∃ C : ℝ, ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → 2 ≤ |z.im| → riemannZeta z ≠ 0 →
    ‖deriv riemannZeta z / riemannZeta z -
        ∑ᶠ ρ ∈ {ρ : ℂ | ρ ∈ NontrivialZeros ∧ |ρ.im - z.im| ≤ 1}, (zetaMult ρ : ℂ) / (z - ρ)‖ ≤
      C * Real.log |z.im|
/-- Littlewood’s zero gap estimate. At every sufficiently large positive t a zero ordinate lies within a constant times 1 / log log log t of t. -/
def ZLittlewood : Prop :=
  ∃ a : ℝ, ∀ᶠ t in atTop, ∃ ρ ∈ NontrivialZeros,
    |ρ.im - t| < a / Real.log (Real.log (Real.log t))
variable {q : ℕ} [modulus_nonzero : NeZero q]
/-- The continued L-function of the primitive character inducing `χ`, at its conductor. -/
def primitiveL (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  χ.primitiveCharacter.LFunction
/-- The distinct zeros of the primitive L-function inducing `χ` in `0 < Re ρ < 1`. -/
def primitiveZeros (χ : DirichletCharacter ℂ q) : Set ℂ :=
  {ρ | primitiveL χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}
/-- The analytic order of the inducing L-function at `ρ` as a natural number. In the open critical strip it is the zero multiplicity, with value zero at regular nonzeros. -/
def primitiveMult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (primitiveL χ) ρ
/-- Ordinary GRH at modulus `q`. Every zero in the open critical strip of the primitive L-function inducing any character modulo `q` lies on the critical line. The principal character contributes the Riemann zeta function. -/
def GRH (q : ℕ) [modulus_nonzero : NeZero q] : Prop :=
  ∀ χ : DirichletCharacter ℂ q, ∀ ρ ∈ primitiveZeros χ, ρ.re = 1 / 2
/-- The primitive local log-derivative estimate for nonprincipal characters. At fixed nonzero `q`, common constants
`C ≥ 0` and `T₀ ≥ 2` work for every nonprincipal character. For `0 < Re z ≤ 2`, `|Im z| ≥ T₀`
and `primitiveL χ z ≠ 0`, the error from the finite sum of `mχ(ρ)/(z − ρ)` over strip zeros within
one unit of `Im z` is at most `C log (2 + |Im z|)`. The principal case uses `Paper2.Z3`. -/
def LogDerivPrimitiveLocal (q : ℕ) [modulus_nonzero : NeZero q] : Prop :=
  ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ z : ℂ, 0 < z.re → z.re ≤ 2 → T₀ ≤ |z.im| → primitiveL χ z ≠ 0 →
        ‖deriv (primitiveL χ) z / primitiveL χ z -
          ∑ᶠ ρ ∈ {ρ ∈ primitiveZeros χ | |ρ.im - z.im| ≤ 1},
            (primitiveMult χ ρ : ℂ) / (z - ρ)‖ ≤ C * Real.log (2 + |z.im|)
/-- The sum of primitive analytic orders at `s`, counting the inducing function once for each character modulo `q`. -/
def totalMult (q : ℕ) [modulus_nonzero : NeZero q] (s : ℂ) : ℕ :=
  ∑ χ : DirichletCharacter ℂ q, primitiveMult χ s
/-- The critical-line point `1/2 + it` at ordinate `t`. -/
def criticalPoint (t : ℝ) : ℂ := 1 / 2 + (t : ℂ) * I
/-- The total primitive multiplicity at the critical-line point of ordinate `t`, summed over characters modulo `q`. -/
def ordinateWeight (q : ℕ) [modulus_nonzero : NeZero q] (t : ℝ) : ℕ :=
  totalMult q (criticalPoint t)
/-- The set of distinct real ordinates with positive total primitive multiplicity on the critical line. -/
def Ordinates (q : ℕ) [modulus_nonzero : NeZero q] : Set ℝ := {t | 0 < ordinateWeight q t}
/-- The principal heat coefficient `1/φ(q)`, as a complex number. -/
def principalWeight (q : ℕ) : ℂ := (q.totient : ℂ)⁻¹
/-- An ordered pair of critical-line ordinates, with diagonal pairs allowed. -/
abbrev OrdinatePair (q : ℕ) [modulus_nonzero : NeZero q] := Ordinates q × Ordinates q
/-- The set of ordered ordinate pairs whose ordinates sum to `τ`, including a diagonal pair when present. -/
def pairFibre (q : ℕ) [modulus_nonzero : NeZero q] (τ : ℝ) : Set (OrdinatePair q) :=
  {p | (p.1 : ℝ) + (p.2 : ℝ) = τ}

/-- Von Mangoldt weight of n if it belongs to class a, zero otherwise. -/
def mangoldtAt (a : ZMod q) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt.residueClass a n

/-- Ordered, weighted sum over two residue classes, initially on Re s > 2.
The zero coordinates have weight zero. -/
def mixedPhi2 (a b : ZMod q) (s : ℂ) : ℂ :=
  ∑' mn : ℕ × ℕ, (mangoldtAt a mn.1 : ℂ) * (mangoldtAt b mn.2 : ℂ) *
    ((mn.1 + mn.2 : ℕ) : ℂ) ^ (-s)

/-- Sum of primitive zero multiplicities at t, each weighted by the character at the inverse of a. -/
def classOrdinateWeight (a : ZMod q) (t : ℝ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (primitiveMult χ (criticalPoint t) : ℂ)

/-- Character weight multiplied by Gamma at the critical point and divided by φ(q). -/
def classGammaWeight (a : ZMod q) (t : ℝ) : ℂ :=
  principalWeight q * classOrdinateWeight a t * Gamma (criticalPoint t)

/-- Product of the two class Gamma weights in the specified order. -/
def mixedPairWeight (a b : ZMod q) (p : OrdinatePair q) : ℂ :=
  classGammaWeight a p.1 * classGammaWeight b p.2

/-- A pair with sum τ and strictly increasing ordinates, counting each unordered pair of distinct ordinates once. -/
abbrev OrientedPair (q : ℕ) [NeZero q] (τ : ℝ) :=
  {p : pairFibre q τ // (p.val.1 : ℝ) < (p.val.2 : ℝ)}

/-- Sum of both orders of the coefficient of one pair. -/
def orientedContribution {τ : ℝ} (coefficient : OrdinatePair q → ℂ)
    (p : OrientedPair q τ) : ℂ :=
  coefficient p.val.val + coefficient p.val.val.swap

/-- Combined weight of a distinct-ordinate pair for classes a and b. -/
abbrev mixedOrientedContribution {τ : ℝ} (a b : ZMod q) (p : OrientedPair q τ) : ℂ :=
  orientedContribution (mixedPairWeight a b) p

/-- Every open interval contains a nonempty open interval where each nonzero sum has at most two contributing pairs. -/
def LocalTwoPairBound {q : ℕ} [NeZero q] (a b : ZMod q) : Prop :=
  ∀ L R : ℝ, L < R → ∃ L' R' : ℝ, L' < R' ∧ Ioo L' R' ⊆ Ioo L R ∧
    ∀ τ ∈ Ioo L' R', τ ≠ 0 → ∀ i j k : OrientedPair q τ,
      mixedOrientedContribution a b i ≠ 0 → mixedOrientedContribution a b j ≠ 0 →
      mixedOrientedContribution a b k ≠ 0 → j ≠ i → k = i ∨ k = j

/-- Sum over distinct ordinates in [−T,T] of the real character weight times the prime twist. -/
def classPrimeMoment (a : ZMod q) (p T : ℝ) : ℂ :=
  ∑ᶠ t ∈ Ordinates q ∩ Icc (-T) T,
    ((classOrdinateWeight a t).re : ℂ) * Complex.exp ((t * Real.log p : ℝ) * I)

/-- Normalized two-sided Landau limit. The factor doubles for a self-inverse class. -/
def ClassPrimeLandau (a : ZMod q) (p : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ classPrimeMoment a p T / (T : ℂ)) atTop
    (𝓝 ((-(Real.log p) / (Real.pi * Real.sqrt p) *
      ((q.totient : ℝ) / 2) * (1 + if a = a⁻¹ then 1 else 0) : ℝ) : ℂ))


/-- Theorem 1.1. Under fixed-modulus GRH, the stated classical estimates and the local
two-pair bound, the series has a meromorphic continuation with natural boundary Re s = 1. -/
theorem mixedGoldbach_natural_boundary {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hGRH : GRH q) (hZ3 : Z3) (hLocal : LogDerivPrimitiveLocal q)
    (hGap : ZLittlewood) {b : ZMod q} (hb : IsUnit b)
    (hCount : LocalTwoPairBound 1 b) {p : ℕ} (hp : p.Prime) (hpClass : (p : ZMod q) = b)
    (hLandau : ClassPrimeLandau b (p : ℝ)) :
    ∃ F : ℂ → ℂ, EqOn F (mixedPhi2 1 b) (halfPlane 2) ∧ MeromorphicOn F HH ∧
      IsNaturalBoundary F HH lineOne := by
  exact ⟨_, GoldbachBoundaries.ResidueClass.mixedGoldbach_natural_boundary
    hq hGRH hZ3 hLocal hGap hb hCount hp hpClass hLandau⟩

/-- The classes 1 and 2 modulo 5, with prime 2 in the Landau estimate. -/
theorem one_two_mod_five_Goldbach_boundary
    (hGRH : GRH 5) (hZ3 : Z3) (hLocal : LogDerivPrimitiveLocal 5)
    (hGap : ZLittlewood) (hCount : LocalTwoPairBound (1 : ZMod 5) 2)
    (hLandau : ClassPrimeLandau (2 : ZMod 5) 2) :
    ∃ F : ℂ → ℂ, EqOn F (mixedPhi2 (1 : ZMod 5) 2) (halfPlane 2) ∧ MeromorphicOn F HH ∧
      IsNaturalBoundary F HH lineOne := by
  exact ⟨_, GoldbachBoundaries.ResidueClass.one_two_mod_five_Goldbach_boundary
    hGRH hZ3 hLocal hGap hCount hLandau⟩

end MixedGoldbach
