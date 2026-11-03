import RequestProject.Deligne.RRLinePow

/-!
# The theta-characteristic form of Mumford's isomorphism (Jorgenson (1.6))

For a theta characteristic `S`, `S^{⊗2} ≅ ω`, with explicit inputs
* `νS`: (7.5.1) for `S`, `λ(S − 𝒪)^{⊗2} ≃ ⟨S, S ⊗ ω^{-1}⟩`;
* `β : ⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S, S⟩^{-1}` (from `S ⊗ ω^{-1} ≅ S^{-1}` and biadditivity);
* `γ : ⟨ω, ω⟩ ≃ ⟨S, S⟩^{⊗4}` (from `S^{⊗2} ≅ ω` and biadditivity in both slots);
* `μ : λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` (Mumford),

we get `thetaVar2 : λ(S)^{⊗2} ⊗ ⟨S,S⟩ ≃ λ(𝒪)^{⊗2}`, `theta8`, and
`thetaMumford : (λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R`, the **fourth power** of Jorgenson's (1.6)
`λ(S) ≃ λ(𝒪)^{-1/2}`. The fourth root itself is not canonical from these inputs; for norms
(positive reals) the fourth power determines the metric statement.
General: any commutative ring, invertible modules, no bases.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  {LS LO Q W PS : Type u} [AddCommGroup LS] [Module R LS] [AddCommGroup LO] [Module R LO]
  [AddCommGroup Q] [Module R Q] [AddCommMonoid W] [Module R W] [AddCommMonoid PS] [Module R PS]
  [Module.Invertible R LS] [Module.Invertible R LO] [Module.Invertible R Q]

/-- **Theta characteristic, (7.5.1) for `S`**: with `νS : λ(S − 𝒪)^{⊗2} ≃ ⟨S, S ⊗ ω^{-1}⟩`
and `β : ⟨S, S ⊗ ω^{-1}⟩ ≃ ⟨S, S⟩^{-1}` (from `S ⊗ ω^{-1} ≅ S^{-1}`),
`λ(S)^{⊗2} ⊗ ⟨S,S⟩ ≃ λ(𝒪)^{⊗2}`. -/
def thetaVar2 (νS : (LO →ₗ[R] LS) ⊗[R] (LO →ₗ[R] LS) ≃ₗ[R] PS) (β : PS ≃ₗ[R] Module.Dual R Q) :
    (LS ⊗[R] LS) ⊗[R] Q ≃ₗ[R] LO ⊗[R] LO :=
  (TensorProduct.congr ((TensorProduct.congr evalEquiv.symm evalEquiv.symm).trans
      (TensorProduct.tensorTensorTensorComm R LO _ LO _)) (LinearEquiv.refl R Q)).trans <|
    (TensorProduct.assoc R _ _ Q).trans <|
      (TensorProduct.congr (LinearEquiv.refl R _)
        ((TensorProduct.congr (νS.trans β) (LinearEquiv.refl R Q)).trans
          (Module.Invertible.linearEquiv R Q))).trans (TensorProduct.rid R _)

/-- **Theta characteristic, eighth power**: with moreover `γ : ⟨ω,ω⟩ ≃ ⟨S,S⟩^{⊗4}`
(from `S^{⊗2} ≅ ω` and biadditivity), `(λ(S)^{⊗2})^{⊗4} ⊗ ⟨ω,ω⟩ ≃ (λ(𝒪)^{⊗2})^{⊗4}`. -/
def theta8 (νS : (LO →ₗ[R] LS) ⊗[R] (LO →ₗ[R] LS) ≃ₗ[R] PS) (β : PS ≃ₗ[R] Module.Dual R Q)
    (γ : W ≃ₗ[R] ⨂[R]^4 Q) :
    ⨂[R]^4 (LS ⊗[R] LS) ⊗[R] W ≃ₗ[R] ⨂[R]^4 (LO ⊗[R] LO) :=
  (TensorProduct.congr (LinearEquiv.refl R _) γ).trans <|
    (powTensor _ _ 4).symm.trans (powCongr 4 (thetaVar2 νS β))

/-- **Theta characteristic against Mumford** (fourth power of Jorgenson (1.6),
`λ(S) ≃ λ(𝒪)^{-1/2}`): with Mumford `μ : λ(𝒪)^{⊗12} ≃ ⟨ω,ω⟩`,
`(λ(S)^{⊗2} ⊗ λ(𝒪))^{⊗4} ≃ R`. The fourth root is not canonical from these inputs. -/
def thetaMumford (νS : (LO →ₗ[R] LS) ⊗[R] (LO →ₗ[R] LS) ≃ₗ[R] PS)
    (β : PS ≃ₗ[R] Module.Dual R Q) (γ : W ≃ₗ[R] ⨂[R]^4 Q) (μ : ⨂[R]^12 LO ≃ₗ[R] W) :
    ⨂[R]^4 ((LS ⊗[R] LS) ⊗[R] LO) ≃ₗ[R] R :=
  cancelTriv (Y := ⨂[R]^8 LO) <|
    (TensorProduct.congr (powTensor _ _ 4) (LinearEquiv.refl R _)).trans <|
    (TensorProduct.assoc R _ _ _).trans <|
    (TensorProduct.congr (LinearEquiv.refl R _)
      (TensorPower.mulEquiv.trans ((TensorPower.cast R LO (by norm_num)).trans μ))).trans <|
    (theta8 νS β γ).trans <|
    (powDouble LO 4).symm
end ArithCoh.Deligne.RR
