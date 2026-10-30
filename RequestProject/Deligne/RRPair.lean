import RequestProject.Deligne.MumfordTheta
import RequestProject.Deligne.RRChart

/-!
# (7.5.1) in Deligne's pairing on curves finite over `ℙ¹_R`, `ω` chart-trivial

On a `P1Cover` (connected base) with `ω ≅ L_w` chart-trivial (part of the cover data, as in
worker C's `MumfordTheta`), and `L = L_t`:

* `sqEval`, `sqDual` (line algebra): `λ(L − 𝒪)^{⊗2} ≃ Hom(λL^{⊗2}, λ𝒪^{⊗2})^∨`.
* `prSerre`: Serre duality on the pairing, `⟨L, ω ⊗ L^{-1}⟩ ≃ Hom(λL^{⊗2}, λ𝒪^{⊗2})`, from
  `serreL : λ(ω ⊗ L^{-1}) ≃ λ(L)` and `serreO : λ(ω) ≃ λ(𝒪)`.
* `prPairTriv`: second-slot biadditivity at `a · b = 1`, `⟨L_t, L_a⟩ ⊗ ⟨L_t, L_b⟩ ≃ R`
  (`canonBiadd`, `prComm`, `prOne`).
* **`var2Pr`**: **(7.5.1) in Deligne's pairing**, `λ(L − 𝒪)^{⊗2} ≃ ⟨L, L ⊗ ω^{-1}⟩ = C.pr t (t w⁻¹)`.
* **`rr12P1`, `rr12P1'`**: Theorem 9.9(iii) with values in Deligne's pairing lines,
  `λ(E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6`, `det E = L_t`.
* `thetaMumfordSerre`: worker C's `thetaMumfordP1` with its (7.5.1) input `νS` discharged.

**General** on `P1Cover`, with `ω` chart-trivial. **Explicit hypotheses:** the two Serre
duality isomorphisms (local trace duality on `P1Cover` is not built), and Mumford `μ`.
Unlike `RRDiff`, no norm-line step is used: `⟨L, ω L^{-1}⟩` is reduced to `λ(L − 𝒪)^{⊗-2}` by
Serre duality alone, as in Deligne §7.5.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

section Lines

variable {R : Type u} [CommRing R]
  {O T : Type u} [AddCommGroup O] [Module R O] [AddCommGroup T] [Module R T]
  [Module.Invertible R O] [Module.Invertible R T]

/-- `(O ⊗ O) ⊗ (Hom(O,T) ⊗ Hom(O,T)) ≃ T ⊗ T`. -/
def sqEval : (O ⊗[R] O) ⊗[R] ((O →ₗ[R] T) ⊗[R] (O →ₗ[R] T)) ≃ₗ[R] T ⊗[R] T :=
  (TensorProduct.tensorTensorTensorComm R O O _ _).trans (TensorProduct.congr evalEquiv evalEquiv)

/-- `λ(L − 𝒪)^{⊗2} ≃ Hom(λL ⊗ λL, λ𝒪 ⊗ λ𝒪)^∨`: the square of `Hom(λ𝒪, λL)` is dual to
`Hom(λL^{⊗2}, λ𝒪^{⊗2})`. -/
def sqDual :
    (O →ₗ[R] T) ⊗[R] (O →ₗ[R] T) ≃ₗ[R] Module.Dual R (T ⊗[R] T →ₗ[R] O ⊗[R] O) :=
  haveI : Module.Invertible R (T ⊗[R] T →ₗ[R] O ⊗[R] O) := invertible_hom _ _
  Module.Invertible.linearEquivDual <|
    cancelTriv (Y := O ⊗[R] O) <|
      (TensorProduct.comm R _ _).trans <| (TensorProduct.assoc R _ _ _).symm.trans <|
        (TensorProduct.congr sqEval (LinearEquiv.refl R _)).trans evalEquiv

end Lines

namespace P1C

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- Second-slot biadditivity at `a · b = 1`: `⟨L_t, L_a⟩ ⊗ ⟨L_t, L_b⟩ ≃ R`. -/
def prPairTriv (t a b : C.A01ˣ) (hab : a * b = 1) : C.pr t a ⊗[R] C.pr t b ≃ₗ[R] R :=
  (TensorProduct.congr (C.prComm t a) (C.prComm t b)).trans <|
    (C.canonBiadd a b t).symm.trans ((C.prOfEq hab rfl).trans (C.prOne t))

variable {t w : C.A01ˣ}
  (serreL : (C.L (w * t⁻¹)).lam ≃ₗ[R] (C.L t).lam) (serreO : (C.L w).lam ≃ₗ[R] (C.L 1).lam)

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma mul_w_inv : t * (w * t⁻¹) = w := by rw [mul_comm w, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Serre duality on the pairing: `⟨L_t, ω ⊗ L_t^{-1}⟩ ≃ Hom(λL_t^{⊗2}, λ𝒪^{⊗2})`. -/
def prSerre : C.pr t (w * t⁻¹) ≃ₗ[R]
    ((C.L t).lam ⊗[R] (C.L t).lam →ₗ[R] (C.L 1).lam ⊗[R] (C.L 1).lam) :=
  LinearEquiv.arrowCongr (TensorProduct.congr (LinearEquiv.refl R _) serreL)
    (TensorProduct.congr ((C.lamOfEq (mul_w_inv C)).trans serreO) (LinearEquiv.refl R _))

/-- **(7.5.1) on a curve finite over `ℙ¹_R`, in Deligne's pairing**, for `L = L_t`, `ω = L_w`:
`λ(L − 𝒪)^{⊗2} ≃ ⟨L, L ⊗ ω^{-1}⟩`. Inputs: Serre duality `λ(ω ⊗ L^{-1}) ≃ λ(L)` (`serreL`) and
`λ(ω) ≃ λ(𝒪)` (`serreO`). Then `⟨L, ω L^{-1}⟩ ≃ λ(L − 𝒪)^{⊗-2}` and second-slot biadditivity
(`canonBiadd` with symmetry) gives `⟨L, L ω^{-1}⟩ ≃ ⟨L, ω L^{-1}⟩^{-1}`. -/
def var2Pr :
    ((C.L 1).lam →ₗ[R] (C.L t).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L t).lam) ≃ₗ[R]
      C.pr t (t * w⁻¹) :=
  haveI := cbun_lam_tensor_invertible (C.L 1) (C.L t)
  (sqDual.trans (prSerre C serreL serreO).dualMap).trans
    (Module.Invertible.linearEquivDual (prPairTriv C t (t * w⁻¹) (w * t⁻¹) (by
      rw [mul_assoc, ← mul_assoc w⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]))).symm

/-- **Theorem 9.9(iii) on a curve finite over `ℙ¹_R`, in Deligne's pairing lines.** For a
vector bundle with `λ(E) = LE`, rank `r`, `det E = L_t`, `ω = L_w`:
`λ(E)^{12} ⊗ I c²(E)^{12} ≃ ⟨ω, ω⟩^{r} ⊗ ⟨det E, det E ⊗ ω^{-1}⟩^6`. Inputs: Mumford `μ` and
the two Serre duality isomorphisms. -/
def rr12P1 {LE : Type u} [AddCommGroup LE] [Module R LE] [Module.Invertible R LE] (r : ℕ)
    (μ : MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^12 LE ⊗[R] ⨂[R]^12 (ic2 R LE (C.L 1).lam (C.L t).lam r) ≃ₗ[R]
      ⨂[R]^r (C.pr w w) ⊗[R] ⨂[R]^6 (C.pr t (t * w⁻¹)) :=
  rr12 r μ (var2Pr C serreL serreO)

/-- `rr12P1` for a model `E` of the vector bundle (`RRBunModel`), literal (9.9.1) form. -/
def rr12P1' (E : RRBunModel R) (μ : MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^12 E.lam ≃ₗ[R] (⨂[R]^E.rk (C.pr w w) ⊗[R] ⨂[R]^6 (C.pr t (t * w⁻¹))) ⊗[R]
      Module.Dual R (⨂[R]^12 (ic2 R E.lam (C.L 1).lam (C.L t).lam E.rk)) :=
  rr12' E.rk μ (var2Pr C serreL serreO)

end P1C

namespace P1C

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)] {s w : C.A01ˣ} (hw : s * s = w)

/-- **Theta characteristic on a `P1Cover`, with (7.5.1) proved**: worker C's
`thetaMumfordP1` with `νS = var2Pr`, so only Serre duality for `S` and `𝒪` and Mumford remain:
`(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R`. -/
def thetaMumfordSerre (serreS : (C.L (w * s⁻¹)).lam ≃ₗ[R] (C.L s).lam)
    (serreO : (C.L w).lam ≃ₗ[R] (C.L 1).lam) (μ : MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^4 (((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] (C.L 1).lam) ≃ₗ[R] R :=
  C.thetaMumfordP1 hw (var2Pr C serreS serreO) μ

end P1C

end ArithCoh.Deligne.RR
