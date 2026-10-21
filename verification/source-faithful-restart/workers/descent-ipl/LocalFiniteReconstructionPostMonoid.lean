import LocalAllLogFinitePostLink
import LocalFiniteReconstructionOrhdMap

/-!
# Rational-function output of the SAME original finite post-link

The chosen inner factor is derived from this post-link's checked reconstruction.
Its correction gives the equivariant, injective and surjective multiplicative
map on original nonnegative rational functions. No additive field map,
independently chosen Galois map or desired compatibility premise is added.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid
open CategoryTheory Iut.Frobenioid
open ActualTautologicalLogFrobenioid LocalAllLogFinitePostLink

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
  (Kpre Ksucc : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] Kpre] [FiniteDimensional ℚ_[p] Ksucc]
  (Γ : AddSubgroup ℝ)
  (post : LogFrobenioid L Kpre Γ ≌ PAdicGalois.GFrob p Ksucc Γ)

local notation "F" => (nativePostEquivalence p L Kpre Ksucc Γ post).functor
local notation "alpha" => postGalois p L Kpre Ksucc Γ post
local notation "Psucc" =>
  Model.toElem (constPhi (OrbitObj (PAdicGalois.GK p Ksucc)) Γ)
    (bGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ)
    (divGal (PAdicGalois.GK p Ksucc) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Ksucc) Γ)
local notation "Ppre" =>
  Model.toElem (constPhi (OrbitObj (PAdicGalois.GK p Kpre)) Γ)
    (bGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ)
    (divGal (PAdicGalois.GK p Kpre) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p Kpre) Γ)

variable (N : OpenNormalSubgroup (PAdicGalois.GK p Kpre)) (a : Γ)

/-- The actual source-arrow inner ambiguity is chosen, never set to one. -/
def postInner : PAdicGalois.GK p Ksucc :=
  (postGalois_action p L Kpre Ksucc Γ post N a).2.choose

theorem postInner_spec (sigma : PAdicGalois.GK p Kpre)
    (e : (F).obj (PAdicGalois.XN N a) ⟶ (F).obj (PAdicGalois.XN N a))
    (he : e ∈ Orhd Psucc ((F).obj (PAdicGalois.XN N a))) :
    PAdicGalois.rfE (Model.conj
      (show Aut ((F).obj (PAdicGalois.XN N a)) from
        Model.autEquiv F (PAdicGalois.XN N a) (PAdicGalois.galHom N a sigma)) e) =
      (postInner p L Kpre Ksucc Γ post N a * alpha sigma *
        (postInner p L Kpre Ksucc Γ post N a)⁻¹) • PAdicGalois.rfE e :=
  (postGalois_action p L Kpre Ksucc Γ post N a).2.choose_spec sigma e he

/-- Corrected rational functions of the SAME actual post-arrow. -/
def postOrhdMap (e : PAdicGalois.XN N a ⟶ PAdicGalois.XN N a) : (PadicAlgCl p)ˣ :=
  PAdicGalois.Bmap F (postInner p L Kpre Ksucc Γ post N a) N a e

theorem postOrhdMap_comp {e e' : PAdicGalois.XN N a ⟶ PAdicGalois.XN N a}
    (he : e ∈ Orhd Ppre (PAdicGalois.XN N a))
    (he' : e' ∈ Orhd Ppre (PAdicGalois.XN N a)) :
    postOrhdMap p L Kpre Ksucc Γ post N a (e ≫ e') =
      postOrhdMap p L Kpre Ksucc Γ post N a e *
        postOrhdMap p L Kpre Ksucc Γ post N a e' :=
  PAdicGalois.Bmap_comp F _ N a he he'

theorem postOrhdMap_equivariant (sigma : PAdicGalois.GK p Kpre)
    {e : PAdicGalois.XN N a ⟶ PAdicGalois.XN N a}
    (he : e ∈ Orhd Ppre (PAdicGalois.XN N a)) :
    postOrhdMap p L Kpre Ksucc Γ post N a
        (Model.conj (PAdicGalois.galIso N a sigma) e) =
      alpha sigma • postOrhdMap p L Kpre Ksucc Γ post N a e :=
  PAdicGalois.Bmap_conj (postInner_spec p L Kpre Ksucc Γ post N a) sigma he

theorem postOrhdMap_injective {e e' : PAdicGalois.XN N a ⟶ PAdicGalois.XN N a}
    (he : e ∈ Orhd Ppre (PAdicGalois.XN N a))
    (he' : e' ∈ Orhd Ppre (PAdicGalois.XN N a))
    (h : postOrhdMap p L Kpre Ksucc Γ post N a e =
      postOrhdMap p L Kpre Ksucc Γ post N a e') : e = e' :=
  PAdicGalois.Bmap_injective F _ N a he he' h

/-- All actual target nonnegative rational functions in the reconstructed
fixed field occur. The fixed subgroup is the one derived from this arrow. -/
theorem postOrhdMap_surjective (y : (PadicAlgCl p)ˣ)
    (hy : ∀ nu ∈ N.toSubgroup.map (alpha).toMonoidHom, nu • y = y)
    (hΓ : PAdicGalois.ord p (Additive.ofMul y) ∈ Γ)
    (h0 : 0 ≤ PAdicGalois.ord p (Additive.ofMul y)) :
    ∃ e : PAdicGalois.XN N a ⟶ PAdicGalois.XN N a,
      e ∈ Orhd Ppre (PAdicGalois.XN N a) ∧
        postOrhdMap p L Kpre Ksucc Γ post N a e = y :=
  PAdicGalois.exists_Bmap_eq (postInner p L Kpre Ksucc Γ post N a)
    (postGalois_action p L Kpre Ksucc Γ post N a).1 y hy hΓ h0

end Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid

#print axioms Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid.postInner_spec
#print axioms Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid.postOrhdMap_comp
#print axioms Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid.postOrhdMap_equivariant
#print axioms Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid.postOrhdMap_injective
#print axioms Iut.SourceFaithful.LocalFiniteReconstructionPostMonoid.postOrhdMap_surjective
