import RequestProject.Deligne.CanonicalPairing
import RequestProject.Deligne.RRTheta

/-!
# The theta-characteristic form on curves finite over `ℙ¹_R` (worker C, MT1)

On a `P1Cover` (two-chart curve finite and locally free over `ℙ¹_R`, connected base), write
`⟨L_a, L_t⟩ = pairDet (L 1) (L a) (L t) (L (a t))` (`pr`). For a theta characteristic
`S = L_s` with `ω = L_w` and `s · s = w` (that is, `S^{⊗2} ≅ ω` in chart frames):

* `thetaBeta`: **`⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S, S⟩^{-1}`**. Here `S ⊗ ω^{-1} = L_{s⁻¹}`; symmetry
  `pairDetComm`; `canonBiadd s s⁻¹ s` with the unit trivialization `⟨𝒪, S⟩ ≃ R` (`prOne`).
* `thetaGamma`: **`⟨ω, ω⟩ ≃ ⟨S, S⟩^{⊗4}`**, from `canonBiadd` in the first slot and, through
  symmetry, in the second.
* `RR.MumfordIso R λ(𝒪) W`: the named type `λ(𝒪)^{⊗12} ≃ W` of Mumford's isomorphism, i.e.
  of the hypothesis `μ` of worker A's `RR.rr12`, `RR.thetaMumford`.
* `thetaMumfordP1`: `RR.thetaMumford` (worker A, `RRTheta.lean`) with these two inputs, so
  `(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R` from (7.5.1) for `S` (`νS`) and Mumford (`μ`) alone.
  `thetaVar2P1`: `λ(S)^{⊗2} ⊗ ⟨S, S⟩ ≃ λ(𝒪)^{⊗2}` from `νS` alone.

**General** (every `P1Cover`, connected base). **Hypotheses** (explicit inputs, not proved
here): `νS` ((7.5.1) for `S` with values in the `pairDet` line; `var2OfSerreData` lands in the
norm line and the comparison is not built) and `μ` (Mumford). The transports `lamOfEq`,
`prOfEq` are `Eq.rec` along equalities of transition units.

**Exponent.** Deligne (9.8)–(9.9) gives only `λ(𝒪)` as a twelfth root of `⟨ω,ω⟩` and (7.5.1);
these determine `λ(S)^{⊗2} ⊗ λ(𝒪)` only up to its fourth power. The text
(`docs/references/deligne_determinant_cohomology_en.tex`, §9.8) has no square-root form.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

namespace RR

/-- **Mumford's isomorphism, as a named hypothesis type**: `λ(𝒪)^{⊗12} ≃ W`, with
`W = ⟨ω, ω⟩` (or `⟨ω, ω⟩ ⊗ 𝒪(Δ)` over a base where the family degenerates). This is exactly
the type of the input `μ` of `RR.rr12`, `RR.rr12Chart`, `RR.thetaMumford`. Canonicity (Mumford's
isomorphism is canonical up to sign, by rigidity over the moduli stack) is **not** encoded:
an inhabitant is a hypothesis unless it comes from one of the instances
(`RR.wMumford`, `RR.wMumC2`: genus one, `MumfordWeierstrass.lean`). -/
abbrev MumfordIso (R : Type u) [CommRing R] (LO W : Type u) [AddCommGroup LO] [Module R LO]
    [AddCommMonoid W] [Module R W] : Type u :=
  ⨂[R]^12 LO ≃ₗ[R] W

end RR

lemma cbun_lam_tensor_invertible {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u}
    [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1] (B B' : CBun R A0 A1) :
    Module.Invertible R (B.lam ⊗[R] B'.lam) :=
  Module.Invertible.instTensorProduct (R := R) (M := B.lam) (N := B'.lam)

namespace P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)]

/-- `⟨L_a, L_t⟩ = det Rf_*((L_a − 𝒪)(L_t − 𝒪))`. -/
abbrev pr (a t : C.A01ˣ) : Type u := pairDet (C.L 1) (C.L a) (C.L t) (C.L (a * t))

/-- `λ(L_u) ≃ λ(L_v)` for `u = v`, by transport. -/
def lamOfEq {u v : C.A01ˣ} (h : u = v) : (C.L u).lam ≃ₗ[R] (C.L v).lam := by
  subst h; exact LinearEquiv.refl R _

/-- `⟨L_a, L_t⟩ ≃ ⟨L_{a'}, L_{t'}⟩` for `a = a'`, `t = t'`, by transport. -/
def prOfEq {a a' t t' : C.A01ˣ} (ha : a = a') (ht : t = t') : C.pr a t ≃ₗ[R] C.pr a' t' := by
  subst ha; subst ht; exact LinearEquiv.refl R _

/-- Symmetry `⟨L_a, L_t⟩ ≃ ⟨L_t, L_a⟩` (`pairDetComm`). -/
def prComm (a t : C.A01ˣ) : C.pr a t ≃ₗ[R] C.pr t a :=
  pairDetComm (C.L 1) (C.L a) (C.L t) (C.L (a * t)) (C.L (t * a)) (C.lamOfEq (mul_comm a t))

/-- The unit element of `⟨𝒪, L_t⟩`: `λ(𝒪) ⊗ λ(L_t) ≃ λ(L_t) ⊗ λ(𝒪)`, the swap. -/
def prOneElt (t : C.A01ˣ) : (C.L 1).lam ⊗[R] (C.L t).lam ≃ₗ[R] (C.L (1 * t)).lam ⊗[R] (C.L 1).lam :=
  (TensorProduct.comm R _ _).trans
    (TensorProduct.congr (C.lamOfEq (one_mul t).symm) (LinearEquiv.refl R _))

/-- `⟨𝒪, L_t⟩ ≃ R`, through the unit element. -/
def prOne (t : C.A01ˣ) : C.pr 1 t ≃ₗ[R] R :=
  haveI := cbun_lam_tensor_invertible (C.L 1) (C.L t)
  (lineOfIso (C.prOneElt t)).symm

/-- `⟨L_a, L_t⟩ ⊗ ⟨L_{a⁻¹}, L_t⟩ ≃ R` (`canonBiadd` at `a · a⁻¹ = 1`). -/
def prInvTriv (a t : C.A01ˣ) : C.pr a t ⊗[R] C.pr a⁻¹ t ≃ₗ[R] R :=
  (C.canonBiadd a a⁻¹ t).symm.trans
    ((C.prOfEq (mul_inv_cancel a) rfl).trans (C.prOne t))


/-- `(Q ⊗ Q) ⊗ (Q ⊗ Q) ≃ Q^{⊗4}`. -/
def four (Q : Type u) [AddCommGroup Q] [Module R Q] :
    (Q ⊗[R] Q) ⊗[R] (Q ⊗[R] Q) ≃ₗ[R] ⨂[R]^4 Q :=
  (TensorProduct.congr (RR.powTwo Q).symm (RR.powTwo Q).symm).trans <|
    (RR.powTwo (⨂[R]^2 Q)).symm.trans (RR.powMul Q 2 2)

variable {s w : C.A01ˣ} (hw : s * s = w)
include hw

omit [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] in
lemma inv_of_sq : s * w⁻¹ = s⁻¹ := by
  rw [← hw, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- **`⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S, S⟩^{-1}`** for `S = L_s`, `ω = L_w`, `s² = w`: `S ⊗ ω^{-1} = L_{s⁻¹}`,
symmetry, and `canonBiadd` at `s · s⁻¹ = 1` with `⟨𝒪, S⟩ ≃ R`. -/
def thetaBeta : C.pr s (s * w⁻¹) ≃ₗ[R] Module.Dual R (C.pr s s) :=
  (C.prOfEq rfl (C.inv_of_sq hw)).trans <| (C.prComm s s⁻¹).trans <|
    (RR.moveRight (Y := C.pr s s) ((TensorProduct.comm R _ _).trans (C.prInvTriv s s))).trans
      (TensorProduct.lid R _)

/-- `⟨S, ω⟩ ≃ ⟨S, S⟩^{⊗2}`: symmetry, `ω = L_{s·s}`, `canonBiadd s s s`. -/
def thetaSω : C.pr s w ≃ₗ[R] C.pr s s ⊗[R] C.pr s s :=
  (C.prComm s w).trans <| (C.prOfEq hw.symm rfl).trans (C.canonBiadd s s s)

/-- **`⟨ω, ω⟩ ≃ ⟨S, S⟩^{⊗4}`** for `s² = w`: `canonBiadd` in the first slot, then symmetry and
`canonBiadd` again (second slot). -/
def thetaGamma : C.pr w w ≃ₗ[R] ⨂[R]^4 (C.pr s s) :=
  (C.prOfEq hw.symm rfl).trans <| (C.canonBiadd s s w).trans <|
    (TensorProduct.congr (C.thetaSω hw) (C.thetaSω hw)).trans (four (C.pr s s))


/-- **Theta characteristic, (7.5.1) for `S`, on a `P1Cover`**: `λ(S)^{⊗2} ⊗ ⟨S, S⟩ ≃ λ(𝒪)^{⊗2}`. -/
def thetaVar2P1
    (νS : ((C.L 1).lam →ₗ[R] (C.L s).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L s).lam) ≃ₗ[R]
      C.pr s (s * w⁻¹)) :
    ((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] C.pr s s ≃ₗ[R] (C.L 1).lam ⊗[R] (C.L 1).lam :=
  RR.thetaVar2 νS (C.thetaBeta hw)

/-- **Theta characteristic against Mumford on a curve finite over `ℙ¹_R`** (fourth power of
Jorgenson (1.6)): for `S = L_s`, `ω = L_w`, `s² = w`, with (7.5.1) for `S`
`νS : λ(S − 𝒪)^{⊗2} ≃ ⟨S, S ⊗ ω^{-1}⟩` and Mumford `μ : λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` as inputs,
`(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R`. The biadditivity inputs of `RR.thetaMumford` are discharged by
`thetaBeta`, `thetaGamma` (from `canonBiadd`). -/
def thetaMumfordP1
    (νS : ((C.L 1).lam →ₗ[R] (C.L s).lam) ⊗[R] ((C.L 1).lam →ₗ[R] (C.L s).lam) ≃ₗ[R]
      C.pr s (s * w⁻¹))
    (μ : RR.MumfordIso R (C.L 1).lam (C.pr w w)) :
    ⨂[R]^4 (((C.L s).lam ⊗[R] (C.L s).lam) ⊗[R] (C.L 1).lam) ≃ₗ[R] R :=
  RR.thetaMumford νS (C.thetaBeta hw) (C.thetaGamma hw) μ

end P1Cover
end ArithCoh.Deligne
