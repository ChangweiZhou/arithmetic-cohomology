/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ActualPAdicGaloisFrobenioid
import LocalFiniteReconstructionGaloisRecon
import Iut.Frobenioid.KummerClass

/-! Exact selected original cover/action primitives; no Kummer pairing import.
See LocalFiniteReconstructionProvenance.json. -/
namespace Iut.Frobenioid
open CategoryTheory
universe w v u
namespace Model
variable {D : Type u} [Category.{v} D]
variable {Φ : DivMonoid.{w} D} {B : GrpOn.{w} D} {divB : DivHom B Φ.toGrpOn}
def conj {X : Model Φ B divB} (α : X ≅ X) (e : X ⟶ X) : X ⟶ X := α.inv ≫ e ≫ α.hom

variable {D' : Type*} [Category D'] {Φ' : DivMonoid.{w} D'} {B' : GrpOn.{w} D'}
  {divB' : DivHom B' Φ'.toGrpOn}
noncomputable def autEquiv (F : Model Φ B divB ⥤ Model Φ' B' divB') [F.Full] [F.Faithful]
    (X : Model Φ B divB) : WithDisc (Aut X) ≃* WithDisc (Aut (F.obj X)) :=
  (Functor.FullyFaithful.ofFullyFaithful F).autMulEquivOfFullyFaithful X

lemma autEquiv_hom (F : Model Φ B divB ⥤ Model Φ' B' divB') [F.Full] [F.Faithful]
    (X : Model Φ B divB) (α : WithDisc (Aut X)) :
    (show Aut (F.obj X) from autEquiv F X α).hom = F.map (show Aut X from α).hom := rfl


end Model
namespace GaloisModel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type} [AddCommGroup M] [DistribMulAction G M]
variable {ℓ : M →+ ℝ} {hℓ : ∀ (g : G) (m : M), ℓ (g • m) = ℓ m} {Γ : AddSubgroup ℝ}
noncomputable def galAut (N : OpenNormalSubgroup G) (a : Γ) (x : G) :
    (⟨OrbitObj.ofONS N, a⟩ : GaloisModel G ℓ hℓ Γ) ≅ ⟨OrbitObj.ofONS N, a⟩ where
  hom := Model.mk1 (OrbitObj.rmul N x) 0 (gammaCone Γ).zero_mem 0 (by
    change a + 0 = a + ⟨ℓ 0, _⟩
    congr 1
    exact Subtype.ext (map_zero ℓ).symm)
  inv := Model.mk1 (OrbitObj.rmul N x⁻¹) 0 (gammaCone Γ).zero_mem 0 (by
    change a + 0 = a + ⟨ℓ 0, _⟩
    congr 1
    exact Subtype.ext (map_zero ℓ).symm)
  hom_inv_id := by
    refine Model.hom_ext rfl ?_ ?_ ?_
    · ext y
      induction y using QuotientGroup.induction_on with
      | H g =>
        change (OrbitObj.rmul N x⁻¹).toFun ((OrbitObj.rmul N x).toFun (QuotientGroup.mk g)) =
          QuotientGroup.mk g
        rw [OrbitObj.rmul_mk, OrbitObj.rmul_mk, mul_inv_cancel_right]
    · simp
    · simp
  inv_hom_id := by
    refine Model.hom_ext rfl ?_ ?_ ?_
    · ext y
      induction y using QuotientGroup.induction_on with
      | H g =>
        change (OrbitObj.rmul N x).toFun ((OrbitObj.rmul N x⁻¹).toFun (QuotientGroup.mk g)) =
          QuotientGroup.mk g
        rw [OrbitObj.rmul_mk, OrbitObj.rmul_mk, inv_mul_cancel_right]
    · simp
    · simp


end GaloisModel
namespace PAdicGalois
variable {p : ℕ} [hp : Fact p.Prime] {E : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {Γ : AddSubgroup ℝ}
variable (N : OpenNormalSubgroup (GK p E)) (a : Γ)
noncomputable abbrev XN : GFrob p E Γ := ⟨OrbitObj.ofONS N, a⟩

local notation "W" => WithDisc (Aut (XN N a))

lemma galAut_hom_eq_id {x : GK p E} (hx : x ∈ N) :
    (GaloisModel.galAut (ℓ := ord p) (hℓ := ord_smul p E) N a x).hom = 𝟙 (XN N a) := by
  refine Model.hom_ext rfl ?_ ?_ ?_
  · exact (OrbitObj.rmul_eq_id_iff N x).mpr hx
  · rfl
  · rfl

/-- **`σ ↦ galAut σ⁻¹`**, the homomorphism `G_E → Aut_C(X)` through `G_E/N`. -/
noncomputable def galHom : GK p E →* W where
  toFun σ := GaloisModel.galAut (ℓ := ord p) (hℓ := ord_smul p E) N a σ⁻¹
  map_one' := Iso.ext (by rw [inv_one]; exact galAut_hom_eq_id N a N.toSubgroup.one_mem)
  map_mul' σ τ := by
    change GaloisModel.galAut N a (σ * τ)⁻¹ =
      (GaloisModel.galAut N a τ⁻¹).trans (GaloisModel.galAut N a σ⁻¹)
    refine Iso.ext (Model.hom_ext rfl ?_ ?_ ?_)
    · change OrbitObj.rmul N (σ * τ)⁻¹ = OrbitObj.rmul N τ⁻¹ ≫ OrbitObj.rmul N σ⁻¹
      rw [OrbitObj.rmul_mul, mul_inv_rev]
    · simp [GaloisModel.galAut]
    · simp [GaloisModel.galAut]

lemma galHom_hom (σ : GK p E) :
    (show Aut (XN N a) from galHom N a σ).hom =
      (GaloisModel.galAut (ℓ := ord p) (hℓ := ord_smul p E) N a σ⁻¹).hom := rfl

lemma continuous_galHom : Continuous (galHom N a) :=
  continuous_of_mul_right_invariant N.toSubgroup N.isOpen _ fun σ ν hν => by
    rw [map_mul]
    have : galHom N a ν = 1 :=
      Iso.ext (galAut_hom_eq_id N a (N.toSubgroup.inv_mem hν))
    rw [this, mul_one]


end PAdicGalois
namespace OrbitObj
variable {G : Type} [Group G] [TopologicalSpace G]
lemma rep_conj_mem {B C : OrbitObj G} (θ : B ≅ C) (f : C ⟶ C) (ξ s : G)
    (hf : f.toFun (QuotientGroup.mk ξ) = QuotientGroup.mk (s * ξ)) :
    (OrbitHom.rep θ.hom * ξ⁻¹ * s * (OrbitHom.rep θ.hom * ξ⁻¹)⁻¹)⁻¹ *
      OrbitHom.rep (θ.hom ≫ f ≫ θ.inv) ∈ B.H := by
  set t := OrbitHom.rep θ.hom
  have ht : θ.hom.toFun (QuotientGroup.mk 1) = QuotientGroup.mk t :=
    (OrbitHom.mk_rep θ.hom).symm
  have h1 : f.toFun (QuotientGroup.mk t) = QuotientGroup.mk (t * ξ⁻¹ * s * ξ) := by
    have e : (QuotientGroup.mk t : G ⧸ C.H) = (t * ξ⁻¹) • QuotientGroup.mk ξ := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
    rw [e, f.map_smul, hf, MulAction.Quotient.smul_mk, smul_eq_mul]
    congr 1
    group
  have h2 : θ.inv.toFun (QuotientGroup.mk t) = QuotientGroup.mk 1 := by
    rw [← ht]
    change (θ.hom ≫ θ.inv).toFun _ = _
    rw [θ.hom_inv_id]
    rfl
  have h3 : θ.inv.toFun (QuotientGroup.mk (t * ξ⁻¹ * s * ξ)) =
      QuotientGroup.mk (t * ξ⁻¹ * s * ξ * t⁻¹) := by
    have e : (QuotientGroup.mk (t * ξ⁻¹ * s * ξ) : G ⧸ C.H) =
        (t * ξ⁻¹ * s * ξ * t⁻¹) • QuotientGroup.mk t := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_right]
    rw [e, θ.inv.map_smul, h2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have hc : (θ.hom ≫ f ≫ θ.inv).toFun (QuotientGroup.mk 1) =
      QuotientGroup.mk (t * ξ⁻¹ * s * (t * ξ⁻¹)⁻¹) := by
    change θ.inv.toFun (f.toFun (θ.hom.toFun _)) = _
    rw [ht, h1, h3]
    congr 1
    group
  have := OrbitHom.mk_rep (θ.hom ≫ f ≫ θ.inv)
  rw [hc] at this
  exact QuotientGroup.eq.mp this.symm


end OrbitObj
end Iut.Frobenioid
#print axioms Iut.Frobenioid.Model.autEquiv
#print axioms Iut.Frobenioid.GaloisModel.galAut
#print axioms Iut.Frobenioid.PAdicGalois.galHom
#print axioms Iut.Frobenioid.OrbitObj.rep_conj_mem
