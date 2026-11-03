import RequestProject.Deligne.MonogenicJacobian
import RequestProject.Deligne.MonogenicKaehlerDual
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# A06 M7: the fundamental local isomorphism over a localization of `k[X]`

* `D_eq_of_equiv`: `Ω_{T/k} ≅ T` with `dx ↦ 1` gives `da = d(a) dx`;
* `locKaehlerEquiv`, `locKaehlerEquiv_D_X`: `Ω_{T/k} ≅ T`, `dX ↦ 1`, for `T` a localization of
  `k[X]` (formally étale base change, `tensorKaehlerEquivOfFormallyEtale`); covers `k[X]_𝔪`
  and `k[X^±]`;
* `locDer`, `locDer_X`, `locD_eq`: `d/dX` on `T`;
* **`kaehlerDualLoc`**, `trace_eq_kaehlerDualLoc`: for `B = T[X]/(f)`, `f` monic, with
  `Ω_{B/k}/PΩ` cyclic at every maximal `P`, `Ω_{B/k} ≃ₗ[k] Hom_T(B, T)`, `ω ↦ Tr(· ω/dX)`.
  No Jacobian hypothesis remains (`jacobian_of_cyclic`).

**General**: any commutative ring `k`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.MK

section loc
variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]

/-- `Ω_{T/k}` free on `dx` (`φ(dx) = 1`) gives the hypothesis `hΩ`: `da = d(a) dx` with
`d = φ ∘ D`. -/
lemma D_eq_of_equiv (φ : Ω[T⁄k] ≃ₗ[T] T) {x : T} (hx : φ (KaehlerDifferential.D k T x) = 1) (a : T) :
    KaehlerDifferential.D k T a =
      (φ.toLinearMap.compDer (KaehlerDifferential.D k T)) a • KaehlerDifferential.D k T x := by
  apply φ.injective
  rw [map_smul, hx, smul_eq_mul, mul_one]; rfl

variable [Algebra k[X] T] [IsScalarTower k k[X] T] (S : Submonoid k[X]) [IsLocalization S T]

/-- **`Ω_{T/k} ≅ T`, `dX ↦ 1`, for a localization `T` of `k[X]`** (formally étale base change of
`Ω_{k[X]/k} = k[X] dX`). -/
def locKaehlerEquiv : Ω[T⁄k] ≃ₗ[T] T :=
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := T) S
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k k[X] T).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
      (KaehlerDifferential.polynomialEquiv (R := k)) ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid k[X] T T

lemma locKaehlerEquiv_D_X :
    locKaehlerEquiv k S (KaehlerDifferential.D k T (algebraMap k[X] T X)) = 1 := by
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := T) S
  simp only [locKaehlerEquiv, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.polynomialEquiv_D, derivative_X, TensorProduct.AlgebraTensorModule.rid_tmul,
    one_smul]

end loc

section locDual
variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
  [Algebra k[X] T] [IsScalarTower k k[X] T] (S : Submonoid k[X]) [IsLocalization S T]

/-- `d/dX` on a localization `T` of `k[X]`. -/
def locDer : Derivation k T T := (locKaehlerEquiv k S).toLinearMap.compDer (KaehlerDifferential.D k T)

lemma locDer_X : locDer k S (algebraMap k[X] T X) = 1 := locKaehlerEquiv_D_X k S

lemma locD_eq (a : T) : KaehlerDifferential.D k T a =
    locDer k S a • KaehlerDifferential.D k T (algebraMap k[X] T X) :=
  D_eq_of_equiv k (locKaehlerEquiv k S) (locKaehlerEquiv_D_X k S) a

variable {f : T[X]} (hf : f.Monic) {n : ℕ} (hd : f.natDegree = n + 1)
  (hcyc : ∀ P : Ideal (AdjoinRoot f), P.IsMaximal → ∃ ω0 : Ω[AdjoinRoot f⁄k],
      ∀ ω : Ω[AdjoinRoot f⁄k], ∃ b : AdjoinRoot f,
        ω - b • ω0 ∈ P • (⊤ : Submodule (AdjoinRoot f) Ω[AdjoinRoot f⁄k]))

include hcyc in
lemma jacobian_loc : ∃ α β : AdjoinRoot f, α * AdjoinRoot.mk f (derivative f) +
    β * AdjoinRoot.mk f (mc (locDer k S) f) = 1 :=
  jacobian_of_cyclic (locDer k S) f (locDer_X k S) hcyc

/-- **The fundamental local isomorphism over a localization of `k[X]`**: for `B = T[X]/(f)`,
`f` monic, with `Ω_{B/k} ⊗ κ(P)` cyclic at every maximal `P` (e.g. `B` smooth of relative
dimension one), `Ω_{B/k} ≃ₗ[k] Hom_T(B, T)`, `ω ↦ Tr(· ω/dX)`. -/
def kaehlerDualLoc : Ω[AdjoinRoot f⁄k] ≃ₗ[k] Module.Dual T (AdjoinRoot f) :=
  kaehlerDual (locDer k S) f (locDer_X k S) (locD_eq k S) hf hd
    (jacobian_loc k S hcyc).choose_spec.choose_spec

lemma trace_eq_kaehlerDualLoc (ω : Ω[AdjoinRoot f⁄k]) (c : AdjoinRoot f) :
    Algebra.trace T (AdjoinRoot f) (c * psi (locDer k S) f ω) =
      kaehlerDualLoc k S hf hd hcyc ω (AdjoinRoot.mk f (derivative f) * c) :=
  trace_eq_kaehlerDual _ _ _ _ _ _ _ ω c

end locDual


end ArithCoh.Deligne.A06.MK
