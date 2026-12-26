import GoldbachBoundaries.Phi2HInf.Defs
import GoldbachBoundaries.PhiR.Statement
import GoldbachBoundaries.Paper2.Statements
import GoldbachBoundaries.Phi2HInf.Proof.M5Boundary
import GoldbachBoundaries.Phi2HInf.Proof.RBoundary

/-!
# A4-37 (Milestone 4): under `(H_∞)`, `Re s = 1` is a natural boundary of `Φ₂`, and `Re s = r − 1` of `Φ_r`

Milestone 4: Φ₂ and Φ_r are assembled from their respective proof modules. Source: the earlier Goldbach working notes
(FF4-37.20, Φ₂; FF4-37.26, Φ_r), proof of record `notes-codex-astra-item31.md` (§§4–6) and
`notes-codex-astra-item40.md`. Plan and step-by-step map: `A4-12-lean-boundaries/PHI2-HINF-PLAN.md`. Build this module
only (`lake build GoldbachBoundaries.Phi2HInf.Statements`); it is **not** wired into `GoldbachBoundaries.lean`.

The two theorems have exactly the shape of the RH versions `GoldbachBoundaries.phi2_natural_boundary` and
`GoldbachBoundaries.phiR_natural_boundary` (`Phi2/Statement.lean`, `PhiR/Statement.lean`), with `RiemannHypothesis`
replaced by `Hinf`, and with these two changes dictated by the mathematics:

1. **Premises.** `Hinf`, `Z1`, `Z2`, `Z3`, `ZLittlewood` and the new `(Stir)` (`Phi2HInf.StirlingStrip`, `Defs.lean`).
   Against the RH statement: `Z1` is now a genuine premise (under RH it was `Phi2Proof.Z1_of_RH`), and `(Stir)` is new
   (route B's unequal-real-part cone, FF4-37.22). `Z4`, `Z5`, `Z6` are **not** taken (the boundary proof never calls
   Prop 7.1; `Z6`'s modulus bound is a corollary of `(Stir)`).

2. **No exact pole/residue catalogue.** The RH existence clause pins the poles to `{2} ∪ {1 + ρ}` with their residues.
   Under `(H_∞)` the continuation has **extra** poles at `ρ + ρ'` (off-line pairs; FF4-37.21, residue (9)), so FF4-37.20
   asserts only single-valued meromorphic continuation plus the boundary, and the existence clause here states just
   `∃ F, MeromorphicOn F HH ∧ EqOn F Φ₂ (halfPlane 2)`. The boundary clause is unchanged: every meromorphic `F` on `HH`
   agreeing with `Φ₂` off a discrete subset of `σ > 2` has `σ = 1` as a natural boundary, in paper 1's sense
   `IsNaturalBoundary`.

Non-vacuity (deliverable 3) is discussed in the plan; `bsup_lt_one_of_hinf` below records the one consequence of
`Hinf` the whole argument rests on.
-/

noncomputable section

open Complex Filter Topology Set Metric

namespace GoldbachBoundaries.Phi2HInf

open GoldbachBoundaries GoldbachBoundaries.Paper2

/-! ## A consequence of `(H_∞)` the cone rests on (real proof) -/

/-- `(H_∞) ⇒ B < 1` (`B = Bsup = sup_ρ β`), the hypothesis of route B's non-cancellation cone (FF4-37.22, which needs
only `B < 1`). This is `Paper2.lem_B_iii`, recorded here to show the premise `Hinf` already delivers the quantitative
input the boundary proof turns on. -/
theorem bsup_lt_one_of_hinf (hH : Hinf) : Bsup < 1 := lem_B_iii hH

/-! ## FF4-37.20 — `Φ₂` under `(H_∞)` -/

/-- **FF4-37.20** (`findings.md`, A4-37; proof of record `notes-codex-astra-item31.md` §§4–6):

Assume `(H_∞)` (for every `δ > 0` only finitely many zeros have `β > 1/2 + δ`), together with the classical inputs
`Z1`, `Z2`, `Z3`, `ZLittlewood` and the Stirling expansion `(Stir)`. Then `Φ₂` continues from `σ > 2` to a
single-valued meromorphic function on `ℍ = {σ > 1}`, and `σ = 1` is a natural boundary of `Φ₂`: no meromorphic function
on any disc centred on the line agrees with `Φ₂` on the part of the disc in `ℍ` (paper 1's `IsNaturalBoundary`, for
every meromorphic continuation `F`).

The shape is `phi2_natural_boundary` with `RiemannHypothesis` replaced by `Hinf` and the exact pole/residue clause
dropped (under `(H_∞)` the continuation also has poles at `ρ + ρ'`; see the module docstring). -/
theorem phi2_hinf_natural_boundary (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) :
    (∃ F : ℂ → ℂ, MeromorphicOn F HH ∧ EqOn F Phi2 (halfPlane 2)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F HH → F =ᶠ[codiscreteWithin (halfPlane 2)] Phi2 →
      IsNaturalBoundary F HH lineOne) := by
  exact ⟨⟨Phi2cHInf, phi2_hinf_continuation hH hZ1 hZ2 hZ3 hStir⟩,
    phi2_hinf_boundary hH hZ1 hZ2 hZ3 hL hStir⟩

/-! ## FF4-37.26 — `Φ_r` under `(H_∞)`, every `r ≥ 2` -/

/-- **FF4-37.26** (`findings.md`, A4-37; proof of record `notes-codex-astra-item40.md`):

Assume `(H_∞)` and the same classical inputs. Then for every integer `r ≥ 2`, `Φ_r` continues from `σ > r` to a
single-valued meromorphic function on `σ > r − 1`, and `σ = r − 1` is a natural boundary of every such continuation.
The proof is the division reduction (eq. (2)): `Φ_r(s) = c_r(s) Φ₂(s − r + 2) + 𝓜_r(s) + 𝓗_r(s)/Γ(s)` with
`c_r(s) = C(r,2)/∏_{j=1}^{r-2}(s − j)` holomorphic and non-zero within distance 1 of the line, `𝓜_r` globally
meromorphic, and `𝓗_r` holomorphic on `σ > r − 1 − (1 − B)/2`; a boundary extension of `Φ_r` would extend `Φ₂` across
`1 + iτ`, contradicting FF4-37.20. The case `r = 2` is FF4-37.20 itself (`PhiR_two : PhiR 2 = Phi2`).

The shape is `phiR_natural_boundary` with `RiemannHypothesis` replaced by `Hinf` and the pole/residue clause dropped. -/
theorem phiR_hinf_natural_boundary (hH : Hinf) (hZ1 : Z1) (hZ2 : Z2) (hZ3 : Z3) (hL : ZLittlewood)
    (hStir : StirlingStrip) {r : ℕ} (hr : 2 ≤ r) :
    (∃ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) ∧ EqOn F (PhiR r) (halfPlane r)) ∧
    (∀ F : ℂ → ℂ, MeromorphicOn F (halfPlane ((r : ℝ) - 1)) →
      F =ᶠ[codiscreteWithin (halfPlane r)] PhiR r →
      IsNaturalBoundary F (halfPlane ((r : ℝ) - 1)) (lineAt ((r : ℝ) - 1))) := by
  obtain ⟨E, hE⟩ := exists_cutoff hH
  exact ⟨⟨PhiRcHInf E r, phiR_hinf_continuation hH hZ1 hZ2 hZ3 hStir hE hr⟩,
    phiR_hinf_boundary hH hZ1 hZ2 hZ3 hL hStir hr⟩

end GoldbachBoundaries.Phi2HInf
