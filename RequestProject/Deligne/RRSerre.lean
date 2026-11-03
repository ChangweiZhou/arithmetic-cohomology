import RequestProject.Deligne.RRPair

/-!
# Serre duality on a `P1Cover` from local trace duality (`ω` chart-trivial)

* `sD C t`: D4d-1's Serre duality data `p1BundleData` for `π_* L_t` on `ℙ¹_R` (matrix `bm t`).
* **`TraceDual C w t`**: local trace duality for `L_t` in coordinates. It identifies the Čech
  complex of `ω ⊗ L_t^{-1} = L_{w t⁻¹}` with the dual side of `sD C t`, the complex of
  `(π_* L_t)^∨ ⊗ ω_{ℙ¹}` (transition `dualM (bm' t)`). This is the statement
  `π_*(ω_X ⊗ L^{-1}) ≅ Hom(π_* L, ω_{ℙ¹})`. It holds when `ω_X` is *defined* as
  `Hom_{𝒪_{ℙ¹}}(π_*𝒪_X, ω_{ℙ¹})` with the residue pairing `Res ∘ Tr`.
* `lamP`, `lamQ`, **`serreOfTrace`**: `λ(ω ⊗ L_t^{-1}) ≃ λ(L_t)`, as `modelIso` + D4d-1's
  Serre duality on `ℙ¹` + `modelIso`. `serreOOfTrace`: `λ(ω) ≃ λ(𝒪)`.
* **`var2Trace`, `rr12Trace`, `thetaTrace`**: `var2Pr`, `rr12P1` and `thetaMumfordSerre`
  with both Serre duality inputs discharged.

**Scope.** General on `P1Cover`, connected base, `ω = L_w`. The remaining non-Mumford
inputs are the coordinate identifications `TraceDual C w t` and `TraceDual C w 1`.
`TraceDual` accepts any Čech isomorphism; the canonical one is the trace-dual frame
(compatible with `Res ∘ Tr`), and `serreOfTrace` depends on this choice. Deriving
`TraceDual C w t` for all `t` from `TraceDual C w 1` needs the self-adjointness of
multiplication for the trace form, which is not proved here.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR.P1C

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- Serre duality data on `ℙ¹_R` for `π_* L_t` (D4d-1), transition matrix `bm t`. -/
abbrev sD (t : C.A01ˣ) : SerreData R :=
  p1BundleData (C.bm t) (C.bm' t) (C.bm_mul_bm' t) (C.bm'_mul_bm t)

/-- **Local trace duality for `L_t`, in coordinates** (`ω = L_w`): the Čech complex of
`ω ⊗ L_t^{-1} = L_{w t⁻¹}` is identified with that of `(π_* L_t)^∨ ⊗ ω_{ℙ¹}`, the dual side of
`sD t` (transition `dualM (bm' t)`). -/
structure TraceDual (w t : C.A01ˣ) where
  τ0 : ((sD C t).N0 × (sD C t).N1) ≃ₗ[R] ((C.L (w * t⁻¹)).M0 × (C.L (w * t⁻¹)).M1)
  τ1 : (sD C t).N01 ≃ₗ[R] (C.L (w * t⁻¹)).M01
  hτ : τ1.toLinearMap ∘ₗ cech2 (sD C t).s0 (sD C t).s1 =
    cech2 (C.L (w * t⁻¹)).r0 (C.L (w * t⁻¹)).r1 ∘ₗ τ0.toLinearMap

/-- `det RΓ(π_* L_t)` on `ℙ¹` is `λ(L_t)`: both are the same window model. -/
def lamP (t : C.A01ˣ) :
    detCx (R := R) (sD C t).P0 (sD C t).P1 (sD C t).p0 (sD C t).p1 ≃ₗ[R] (C.L t).lam :=
  haveI := (C.L t).fP0
  haveI := (C.L t).pP0
  modelIso (C.L t).model (C.L t).model (sD C t).hP0 (sD C t).hP1 (C.L t).hP0
    (hasRank_of_basis (Pi.basisFun R _))

/-- `λ(L_{w t⁻¹}) ≃ det RΓ((π_* L_t)^∨ ⊗ ω_{ℙ¹})`, along the trace duality. -/
def lamQ {w t : C.A01ˣ} (T : TraceDual C w t) :
    (C.L (w * t⁻¹)).lam ≃ₗ[R] detCx (R := R) (sD C t).Q0 (sD C t).Q1 (sD C t).q0 (sD C t).q1 :=
  haveI := (C.L (w * t⁻¹)).fP0
  haveI := (C.L (w * t⁻¹)).pP0
  modelIso (C.L (w * t⁻¹)).model ((sD C t).modelQ.comp (isQIso_of_iso T.τ0 T.τ1 T.hτ))
    (C.L (w * t⁻¹)).hP0 (hasRank_of_basis (Pi.basisFun R _)) (sD C t).hQ0 (sD C t).hQ1

/-- **Serre duality `λ(ω ⊗ L_t^{-1}) ≃ λ(L_t)` from local trace duality**: `lamQ`, then
D4d-1's Serre duality on `ℙ¹` (`(sD t).det`), then `lamP`. -/
def serreOfTrace {w t : C.A01ˣ} (T : TraceDual C w t) : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam :=
  (lamQ C T).trans ((sD C t).det.trans (lamP C t))

/-- `λ(ω) ≃ λ(𝒪)` from trace duality at `t = 1`. -/
def serreOOfTrace {w : C.A01ˣ} (T : TraceDual C w 1) : (C.L w).lam ≃ₗ[R] (C.L 1).lam :=
  (C.lamOfEq (by rw [inv_one, mul_one])).trans (serreOfTrace C T)

/-- **(7.5.1) in Deligne's pairing from local trace duality**: `var2Pr` with both Serre duality
inputs supplied by `serreOfTrace`. -/
def var2Trace {w t : C.A01ˣ} (TL : TraceDual C w t) (TO : TraceDual C w 1) :
    ((C.L 1).lam →ₗ[R] (C.L t).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L t).lam) ≃ₗ[R]
      C.pr t (t * w⁻¹) :=
  var2Pr C (serreOfTrace C TL) (serreOOfTrace C TO)

/-- **Theorem 9.9(iii) on a `P1Cover`, in Deligne's pairing lines, with Serre duality proved
from local trace duality.** Remaining inputs: the trace duality identifications and Mumford. -/
def rr12Trace {w t : C.A01ˣ} (TL : TraceDual C w t) (TO : TraceDual C w 1)
    {LE : Type u} [AddCommGroup LE] [Module R LE] [Module.Invertible R LE] (r : ℕ)
    (μ : MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (ic2 R LE (C.L 1).lam (C.L t).lam r) ≃ₗ[R]
      ⨂[R]^r (C.pr w w) ⊗[R] ⨂[R]^6 (C.pr t (t * w⁻¹)) :=
  rr12P1 C (serreOfTrace C TL) (serreOOfTrace C TO) r μ

/-- **Theta form with Serre duality from local trace duality** (`S = L_s`, `s² = w`). -/
def thetaTrace {s w : C.A01ˣ} (hw : s * s = w) (TS : TraceDual C w s) (TO : TraceDual C w 1)
    (μ : MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^4 (((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] (C.L 1).lam) ≃ₗ[R] R :=
  thetaMumfordSerre C hw (serreOfTrace C TS) (serreOOfTrace C TO) μ

end ArithCoh.Deligne.RR.P1C
