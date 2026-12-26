import GoldbachBoundaries.Defs

/-!
# Phi2HInf: the one new named premise for the `Φ₂`/`Φ_r` natural boundary under `(H_∞)`

Milestone 1 (statements and plan only). Source: the earlier Goldbach working notes
(FF4-37.20, .22, .23, .26) and the route-B proof of record `notes-codex-astra-item31.md`,
`notes-codex-astra-item40.md`. Plan: `A4-12-lean-boundaries/PHI2-HINF-PLAN.md`.

The `(H_∞)` development of `Φ₂` reuses every classical premise of the RH development as a named `Prop` of
`Paper2/Defs.lean`: `Hinf` (the hypothesis itself), `Z1` (reflection/conjugation symmetry of the zeros, which under RH
was free as `Z1_of_RH` but is a genuine input here), `Z2` (Riemann–von Mangoldt window count), `Z3` (local expansion of
`ζ'/ζ`), and `ZLittlewood` (the gap theorem). See the plan for the exact map.

The one input that is **new relative to the RH `Φ₂` development** is the uniform sectorial log-Stirling expansion of
`Γ` on a vertical strip, [DLMF 5.11.3]. The RH development never needed it: its non-cancellation lemma (`bKer_cone`,
`Phi2/Fill/bKer_cone.lean`) runs on the **critical line only**, where `|Γ(1/2 + it)|² = π / cosh πt` (an exact
reflection identity) and the phase drift is controlled by the digamma/Euler-limit route. Route B's cone (FF4-37.22)
collides zeros of **unequal real parts** `b, c ∈ [1 - B, B]`, and its non-cancellation turns on the extra phase
`π(b - c)/2` in `arg Γ(b + it)`. That phase is exactly the content of the complex Stirling expansion and is not an
upper bound: `Z6` (the modulus bound `|Γ(x + iy)| ≤ C(1 + |y|)^{x₂} e^{-π|y|/2}`) does not supply it.
-/

noncomputable section

open Complex Filter Topology Set Metric

namespace GoldbachBoundaries.Phi2HInf

/-- **(Stir)**, the uniform sectorial Stirling expansion of `Γ` on a vertical strip, in relative-error form
([DLMF 5.11.3], §5.11(i)): for `x₁ ≤ Re z ≤ x₂` and `|Im z|` large,
`Γ(z) = exp((z - ½) Log z − z + ½ log 2π) · (1 + O(1 / |Im z|))`, uniformly.

This single input carries both facts route B's cone needs (`notes-codex-astra-item31.md` §5, eq. (13)–(14)):
the sharp modulus `|Γ(b + it)| = √(2π) t^{b-1/2} e^{-πt/2}(1 + O(1/t))` and, decisively, the
unwrapped phase `t log t − t + (π/2)(b − ½) + O(1/t)` of `Γ(b + it)` (not the principal `arg Γ(z)`; the statement
below is the multiplicative complex asymptotic). The displayed main term uses the principal branch `Complex.log`:
sufficiently high parts of a fixed vertical strip avoid the negative real axis and lie in a fixed sector
`|arg z| ≤ π − δ`, where principal `Complex.log` is the right branch (an arbitrary strip need not lie in the right
half-plane).

Classical and sourced: [DLMF 5.11.3], the leading truncation of the log-Gamma asymptotic series, valid uniformly in
`|arg z| ≤ π − δ`. Mathlib has real Stirling (`Real.Gamma`) and `Complex.Gamma`, but a *uniform complex* log-Γ
asymptotic on a strip is (as of the pinned toolchain) not available; a filler should re-check
`Mathlib/Analysis/SpecialFunctions/Gamma/` and PNT+ before deciding to prove it versus keep it a premise. `Z6` is its
modulus corollary, so `Z6` is not listed separately in the `Φ₂`/`Φ_r` statements; a filler may instead keep `Z6` for
the summability bound and use `(Stir)` only for the phase (a reversible choice, like the `(Z3)` decision in
`HINF-PLAN.md`). -/
def StirlingStrip : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → ∃ C T₀ : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, x₁ ≤ z.re → z.re ≤ x₂ → T₀ ≤ |z.im| →
      ‖Complex.Gamma z -
          Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖ ≤
        C / |z.im| *
          ‖Complex.exp ((z - 1 / 2) * Complex.log z - z + (1 / 2) * Complex.log (2 * (Real.pi : ℂ)))‖

end GoldbachBoundaries.Phi2HInf
