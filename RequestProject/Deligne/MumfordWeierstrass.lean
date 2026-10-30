import RequestProject.Deligne.RRChart
import RequestProject.Deligne.MumfordTheta
import RequestProject.Mumford.UniversalWeierstrass.DRRIso

/-!
# Mumford's isomorphism for the Weierstrass family on Deligne's lines (worker C, MT1)

Genus one: the instances of `RR.MumfordIso` (the input `μ` of `RR.rr12`, `rr12Chart`,
`thetaMumford`) on Deligne's `λ(𝒪) = rrLamO (weierstrassData W)`.

* `wLamEquiv`: **Deligne's `λ(𝒪)` is the old `λ(𝒪)`**. Both live on the model `H⁰ →0 H¹`:
  `Hom(⋀¹H¹, ⋀¹H⁰) ≃ Hom(H¹, H⁰) ≃ H⁰ ⊗ (H¹)^∨ = lambdaO W` (`exteriorPower.oneEquiv`,
  `dualTensorHomEquiv`), with no choices. (D4c-2's `lam0Equiv` in `WeierstrassTwist.lean`
  cannot be imported together with `LambdaCompare.lean`: both declare
  `ArithCoh.UniversalWeierstrass.lam0Equiv`.)
* `wMumford`: `λ(𝒪)^{⊗12} ≃ 𝒪`, i.e. `lambdaPow12Equiv` of `universalWeierstrass_mumford`
  transported; `wMumford_section`: the Mumford section `Δ · ell^{⊗12}` (`wMumfordSection_eq`:
  `Δ · wGen^{⊗12}`) goes to `Δ`.
* `wMumC2`: the `𝒪(Δ)` form `λ(𝒪)^{⊗12} ≃ c2Line W` (`mumC2`, `Δ` a non-zero-divisor);
  `wMumC2_section`: the Mumford section goes to the canonical section of `𝒪(Δ)`.
  Here `⟨ω, ω⟩` is trivialized by `⟨η, η⟩` (`DRRIso.lean`).
* `wRR12`: **Theorem 9.9(iii) for the Weierstrass family with no Mumford hypothesis**:
  `RR.rr12Chart` with `L = 𝒪(3m·O)` (`wT W m`) and `μ = wMumford`.

**Instance only** (Weierstrass family, any nontrivial `k`). The `𝔾ₘ`/change-of-variables
invariance, base change and the uniqueness up to sign over `ℤ[a]` are the theorems of
`Closing.lean` on the old line; they transfer along the fixed isomorphism `wLamEquiv`, and are
not restated here.
-/

noncomputable section
open TensorProduct Module

namespace ArithCoh.Deligne.RR

open ArithCoh.UniversalWeierstrass

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **Deligne's `λ(𝒪)` of the Weierstrass family is the old `λ(𝒪)`**: on the common model
`H⁰ →0 H¹` (`weierstrassData`), `Hom(⋀¹H¹, ⋀¹H⁰) ≃ Hom(H¹, H⁰) ≃ H⁰ ⊗ (H¹)^∨`
(`exteriorPower.oneEquiv`, `dualTensorHomEquiv`). No choices. -/
def wLamEquiv : rrLamO (SerreData.weierstrassData W) ≃ₗ[k] lambdaO W :=
  haveI : Module.Free k (H1 W) := Module.Free.of_equiv (h1Equiv W).symm
  (LinearEquiv.arrowCongr (exteriorPower.oneEquiv k (H1 W)) (exteriorPower.oneEquiv k (H0 W))).trans
    <| (dualTensorHomEquiv k (H1 W) (H0 W)).symm.trans (TensorProduct.comm k _ _)

/-- **Mumford for the Weierstrass family on Deligne's line**: `λ(𝒪)^{⊗12} ≃ 𝒪`,
`lambdaPow12Equiv` transported by `wLamEquiv`. -/
def wMumford : MumfordIso k (rrLamO (SerreData.weierstrassData W)) k :=
  (powCongr 12 (wLamEquiv W)).trans (lambdaPow12Equiv W)

/-- The Mumford section `Δ · ell^{⊗12}` on Deligne's line. -/
def wMumfordSection : ⨂[k]^12 (rrLamO (SerreData.weierstrassData W)) :=
  (powCongr 12 (wLamEquiv W)).symm (mumfordSection W)

theorem wMumford_section : wMumford W (wMumfordSection W) = W.Δ := by
  rw [wMumford, wMumfordSection, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    mumford_iso]


/-- The generator of Deligne's `λ(𝒪)` corresponding to `ell = (1,1) ⊗ xi^∨`. -/
def wGen : rrLamO (SerreData.weierstrassData W) := (wLamEquiv W).symm (ell W)

theorem wMumfordSection_eq :
    wMumfordSection W = W.Δ • PiTensorProduct.tprod k (fun _ : Fin 12 => wGen W) := by
  rw [wMumfordSection, mumfordSection, LinearEquiv.map_smul, ellPow12, powCongr, PiTensorProduct.congr_symm_tprod]
  rfl

section Chart
variable (m : ℕ)
local instance wiM0 : Module (YRing W) (wT W m).M0 := inferInstanceAs (Module (YRing W) (YRing W))
local instance wiT0 : IsScalarTower k (YRing W) (wT W m).M0 :=
  inferInstanceAs (IsScalarTower k (YRing W) (YRing W))
local instance wiN0 : Module (YRing W) (SerreData.weierstrassData W).N0 :=
  inferInstanceAs (Module (YRing W) (YRing W))
local instance wiTN : IsScalarTower k (YRing W) (SerreData.weierstrassData W).N0 :=
  inferInstanceAs (IsScalarTower k (YRing W) (YRing W))
local instance wiF0 : Module.Finite k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W] (wT W m).M0) :=
  finite_odSelf (zDiv W m)
local instance wiP0 : Module.Projective k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W] (wT W m).M0) :=
  projective_odSelf (zDiv W m)
local instance wiF1 : Module.Finite k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W]
    (SerreData.weierstrassData W).N0) := finite_odSelf (zDiv W m)
local instance wiP1 : Module.Projective k ((YRing W ⧸ Ideal.span {(zDiv W m).f}) ⊗[YRing W]
    (SerreData.weierstrassData W).N0) := projective_odSelf (zDiv W m)

/-- **Theorem 9.9(iii) for the Weierstrass family, no Mumford hypothesis**: `rr12Chart` with
`SL = wT W m` (`L = 𝒪(3m·O)`), `SO = weierstrassData`, `D = V(z^m)` and `μ = wMumford`.
For a bundle `E` (model) with `det E = 𝒪(3m·O)` (not checked: `E` enters only through `λ(E)`
and `rk E`), `λ(E)^{12} ⊗ I c²(E)^{12} ≃ 𝒪^{rk E} ⊗ ⟨𝒪(D), L ⊗ ω^{-1}⟩^6`. -/
def wRR12 (E : RRBunModel k) :
    ⨂[k]^12 E.lam ⊗[k] ⨂[k]^12 (ic2 k E.lam (rrLamO (SerreData.weierstrassData W))
        (rrLamL (wT W m)) E.rk) ≃ₗ[k]
      ⨂[k]^E.rk k ⊗[k] ⨂[k]^6 (rrPairL (wT W m) (SerreData.weierstrassData W) (zDiv W m)) :=
  rr12Chart (wT W m) (SerreData.weierstrassData W) (zDiv W m) E (wMumford W)
    (twC W m) (uZ W m) (cechTw_L W m) (twC W m) (uZ W m) (cechTw_ω W m) (h1B W) (q1B W m)
    (hasRank_odSelf (zDiv W m)) (hasRank_odSelf (zDiv W m))

end Chart

variable {W} (hΔ : W.Δ ∈ nonZeroDivisors k)

/-- **Mumford in the `𝒪(Δ)` form** (`mumC2`) on Deligne's line: `λ(𝒪)^{⊗12} ≃ 𝒪(Δ)`, for `Δ` a
non-zero-divisor; this is `W` = `⟨ω,ω⟩ ⊗ 𝒪(Δ)` with `⟨ω, ω⟩` trivialized by `⟨η, η⟩`. -/
def wMumC2 : MumfordIso k (rrLamO (SerreData.weierstrassData W)) (c2Line W) :=
  (powCongr 12 (wLamEquiv W)).trans ((lam0Pow12Equiv W).symm.trans (mumC2 hΔ))

theorem wMumC2_section : wMumC2 hΔ (wMumfordSection W) = c2Section W := by
  rw [wMumC2, wMumfordSection, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.trans_apply, ← lam0Pow12_mumford, LinearEquiv.symm_apply_apply, mumC2_section]

end ArithCoh.Deligne.RR
