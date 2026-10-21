import LocalTemperedCompatibleExtension
import ActualOriginalThetaAffineSchemePath

/-!
# Endpoint independence of the original W-Galois class

An ordinary finite-etale path transfers algebraic level points and the unique
transitivity of their actual R-algebra automorphisms. These are exactly the two
endpoint-dependent fields of galClassW; all model and universal-cover objects
are retained. The ordinary path is supplied by the already proved connected
scheme theorem, not by an assumed tempered natural isomorphism.

This derives target Galois transitivity. Target domination is reduced to the
existing, independent target IsDominating theorem: actual universal-cover
surjectivity supplies the source point required by TargetDominating. Existence
of a compatible two-endpoint family is still a separate obligation.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisObject TemperedFundamentalGroups.GaloisLimit

namespace Iut.SourceFaithful.LocalTemperedEndpointClass

section AlgebraicPoints
variable {R : Type u} [CommRing R]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra R Ω₀] [Algebra R Ω₁]

variable (beta :
  (CommAlgCat.FiniteEtale.fiber.{u} R Ω₀ ⋙ FintypeCat.incl) ≅
    (CommAlgCat.FiniteEtale.fiber.{u} R Ω₁ ⋙ FintypeCat.incl))
variable (B : Type u) [CommRing B] [Algebra R B]
  [Algebra.Etale R B] [Module.Finite R B]

/-- Only the algebraic level point is transported by the ordinary path. -/
def levelPointEquiv : (B →ₐ[R] Ω₀) ≃ (B →ₐ[R] Ω₁) :=
  (beta.app (Opposite.op (CommAlgCat.FiniteEtale.of R B))).toEquiv

/-- Naturality retains the SAME actual algebra automorphism of B. -/
theorem levelPointEquiv_comp (t : B →ₐ[R] Ω₀) (sigma : B ≃ₐ[R] B) :
    levelPointEquiv beta B (t.comp (sigma : B →ₐ[R] B)) =
      (levelPointEquiv beta B t).comp (sigma : B →ₐ[R] B) := by
  have h := congrArg (fun f => f t)
    (beta.hom.naturality (CommAlgCat.FiniteEtale.ofHom (sigma : B →ₐ[R] B)).op)
  exact h

include beta in
/-- The finite-level unique transitivity in galClassW is endpoint independent. -/
theorem level_unique_transitivity
    (hgal : ∀ t t' : B →ₐ[R] Ω₀, ∃! sigma : B ≃ₐ[R] B,
      t.comp (sigma : B →ₐ[R] B) = t') :
    ∀ t t' : B →ₐ[R] Ω₁, ∃! sigma : B ≃ₐ[R] B,
      t.comp (sigma : B →ₐ[R] B) = t' := by
  intro t t'
  let e := levelPointEquiv beta B
  obtain ⟨sigma,hsigma,hunique⟩ := hgal (e.symm t) (e.symm t')
  have hcomp (tau : B ≃ₐ[R] B) :
      e ((e.symm t).comp (tau : B →ₐ[R] B)) = t.comp (tau : B →ₐ[R] B) := by
    rw [levelPointEquiv_comp,Equiv.apply_symm_apply]
  refine ⟨sigma,?_,fun tau htau => hunique tau (e.injective ?_)⟩
  · exact (hcomp sigma).symm.trans ((congrArg e hsigma).trans (e.apply_symm_apply t'))
  · exact (hcomp tau).trans (htau.trans (e.apply_symm_apply t').symm)

end AlgebraicPoints

section ModelClass
variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra R Ω₀] [Algebra R Ω₁]

/-- Transfer exactly the two finite-level endpoint fields; preserve the
original level, model, W-predicate and universal-cover isomorphism. -/
theorem galClassW_transfer (beta :
    (CommAlgCat.FiniteEtale.fiber.{u} R Ω₀ ⋙ FintypeCat.incl) ≅
      (CommAlgCat.FiniteEtale.fiber.{u} R Ω₁ ⋙ FintypeCat.incl)) (P : Level O R A → Prop)
    {X : TempObj O R A} (hX : galClassW O R A Ω₀ P X) :
    galClassW O R A Ω₁ P X := by
  obtain ⟨Lv,hsub,hnoeth,ht0,hqs,hconn,hdim,z₀,hP,⟨t⟩,hgal,
    hidem,hact,hss,hdom,hiso⟩ := hX
  letI := Lv.L.etale
  letI := Lv.L.finite
  exact ⟨Lv,hsub,hnoeth,ht0,hqs,hconn,hdim,z₀,hP,
    ⟨levelPointEquiv beta Lv.L.B t⟩,
    level_unique_transitivity beta Lv.L.B hgal,hidem,hact,hss,hdom,hiso⟩

/-- Endpoint independence follows from the CONSTRUCTED ordinary path on the
same connected Spec R. No tempered path is assumed or constructed here. -/
theorem galClassW_eq [IsSepClosed Ω₀] [IsSepClosed Ω₁]
    [ConnectedSpace (Spec (.of R))] (P : Level O R A → Prop) :
    galClassW O R A Ω₀ P = galClassW O R A Ω₁ P := by
  obtain ⟨beta⟩ := ActualOriginalThetaAffineSchemePath.nonempty_typeFiberIso R Ω₀ Ω₁
  funext X
  exact propext ⟨galClassW_transfer beta P,galClassW_transfer beta.symm P⟩

end ModelClass

section TemperedFibres
variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁

/-- A class object's algebraic point lifts through its actual universal
covering, so its original tempered fibre is nonempty. -/
theorem galClassW_fibre_nonempty (P : Level O R A → Prop)
    {X : TempObj O R A} (hX : galClassW O R A Ω₀ P X) :
    Nonempty ((Φ₀).obj X) := by
  obtain ⟨Lv,hsub,hnoeth,ht0,hqs,hconn,hdim,z₀,-,⟨t⟩,-,-,-,-,-,⟨iso⟩⟩ := hX
  letI := hnoeth
  letI := ht0
  letI := hqs
  letI := hconn
  let hp := universalCovering.isUniversalCovering.{u,u,u} hdim z₀
  haveI := hp.connectedSpace
  obtain ⟨e,he⟩ := hp.isCoveringMap.surjective_of_connectedSpace (Lv.sp V₀ hV₀ t)
  let q : PreFibre Ω₀ V₀ hV₀ (universalObj Lv hdim z₀) := prePt V₀ hV₀ t e he
  exact ⟨(Φ₀).map iso.inv (Quotient.mk _ q)⟩

variable [Subsingleton A] [IsSepClosed Ω₀] [IsSepClosed Ω₁]
  [ConnectedSpace (Spec (.of R))]

/-- Target transitivity on the SOURCE W-class, derived from its endpoint
independence and the original target Galois theorem. -/
theorem target_isGaloisClass (P : Level O R A → Prop) :
    IsGaloisClass Φ₁ (galClassW O R A Ω₀ P) := by
  intro X hX
  apply isGaloisClass_galClassW V₁ hV₁ P X
  simpa only [galClassW_eq (Ω₀ := Ω₀) (Ω₁ := Ω₁) P] using hX

/-- An independently established target domination theorem supplies every
TargetDominating witness; source pointing is constructed by covering
surjectivity. No compatible family or tempered path is used. -/
theorem targetDominating_of_isDominating {x : R}
    (hdom₁ : IsDominating Φ₁ (galClassW O R A Ω₁ (Level.IsW x))) :
    LocalTemperedCompatibleExtension.TargetDominating (A := A) V₀ hV₀ V₁ hV₁
      (x := x) := by
  intro X z
  obtain ⟨q,f,hf⟩ := dom₁ hdom₁ X z
  have hmem : galClassW O R A Ω₀ (Level.IsW x) q.G := by
    simpa only [galClassW_eq (Ω₀ := Ω₀) (Ω₁ := Ω₁) (Level.IsW x)] using q.mem
  obtain ⟨s⟩ := galClassW_fibre_nonempty V₀ hV₀ (Level.IsW x) hmem
  exact ⟨⟨q.G,hmem,s⟩,f,q.g,hf⟩

end TemperedFibres
end Iut.SourceFaithful.LocalTemperedEndpointClass

#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.levelPointEquiv
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.levelPointEquiv_comp
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.level_unique_transitivity
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.galClassW_transfer
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.galClassW_eq
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.galClassW_fibre_nonempty
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.target_isGaloisClass
#print axioms Iut.SourceFaithful.LocalTemperedEndpointClass.targetDominating_of_isDominating
