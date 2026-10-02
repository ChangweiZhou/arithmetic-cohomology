module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Module.FinitePresentation

/-! Finite algebraic presentations produce actual finite presentations of affine tilde sheaves.
This supplies a local algebraic ingredient for CI6; it does not assert the global pushforward bridge. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry

namespace SheafOfModules
section
variable {C : Type u} [Category.{u} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, (J.over X).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

local instance : HasWeakSheafify J AddCommGrpCat.{u} := HasSheafify.isRightAdjoint
local instance (V : C) : HasWeakSheafify (J.over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

instance {M N : SheafOfModules.{u} R} (f : M ⟶ N) [IsIso f]
    (P : Presentation M) [P.IsFinite] : (P.of_isIso f).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite P.generators.I)⟩
  finite_relations := inferInstanceAs (Finite P.relations.I)

/-- The identity presentation of a free module sheaf has no relations. -/
def presentationFree (I : Type u) : Presentation (free (R := R) I) :=
  presentationOfIsCokernelFree (0 : free (R := R) PEmpty.{u+1} ⟶ free I)
    (𝟙 (free I)) (by simp) (CokernelCofork.IsColimit.ofId _ rfl)

instance (I : Type u) [Finite I] : (presentationFree (R := R) I).IsFinite where
  isFiniteType_generators := ⟨inferInstanceAs (Finite I)⟩
  finite_relations := inferInstanceAs (Finite PEmpty.{u+1})

/-- The structure module has one generator and no relations. -/
def presentationUnit : Presentation (unit R) :=
  (presentationFree (R := R) PUnit.{u+1}).of_isIso
    (coproductUniqueIso (fun _ : PUnit.{u+1} ↦ unit R)).hom

instance : (presentationUnit (R := R)).IsFinite := by
  dsimp [presentationUnit]
  infer_instance

section
variable {D : Type u} [Category.{u} D] {K : GrothendieckTopology D}
  {S : Sheaf K RingCat.{u}}
  [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [K.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]

local instance : HasWeakSheafify K AddCommGrpCat.{u} := HasSheafify.isRightAdjoint

instance {M : SheafOfModules.{u} R} (P : Presentation M) [P.IsFinite]
    (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [PreservesColimitsOfSize.{u, u} F] (η : F.obj (unit R) ≅ unit S) :
    (P.map F η).IsFinite where
  isFiniteType_generators := ⟨by simpa using (inferInstance : Finite P.generators.I)⟩
  finite_relations := by simpa using (inferInstance : Finite P.relations.I)
end

instance {M : SheafOfModules.{u} R} (P : Presentation M) [P.IsFinite] :
    P.quasicoherentData.IsFinitePresentation where
  isFinite_presentation U := by
    dsimp [Presentation.quasicoherentData]
    infer_instance

/-- Transport the actual local presentations along an isomorphism. -/
def QuasicoherentData.ofIsIso {M N : SheafOfModules.{u} R} (f : M ⟶ N) [IsIso f]
    (q : QuasicoherentData.{u} M) : QuasicoherentData.{u} N where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  presentation i := (q.presentation i).of_isIso
    ((pushforward (F := Over.forget (q.X i)) (𝟙 (R.over (q.X i)))).map f)

instance : (isQuasicoherent R).IsClosedUnderIsomorphisms where
  of_iso e := by
    intro ⟨⟨q⟩⟩
    exact ⟨⟨q.ofIsIso e.hom⟩⟩

instance {M N : SheafOfModules.{u} R} (f : M ⟶ N) [IsIso f]
    (q : QuasicoherentData.{u} M) [q.IsFinitePresentation] :
    (q.ofIsIso f).IsFinitePresentation where
  isFinite_presentation i := by
    dsimp [QuasicoherentData.ofIsIso]
    infer_instance

instance : (isFinitePresentation R).IsClosedUnderIsomorphisms where
  of_iso e := by
    intro ⟨q, hq⟩
    exact ⟨q.ofIsIso e.hom, inferInstance⟩

end
end SheafOfModules

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

namespace ArithCoh.ClosedImmersion

variable {R : CommRingCat.{u}}

/-- A genuinely finite global sheaf presentation supplies Mathlib's local FP predicate. -/
theorem isFinitePresentation_of_presentation {X : Scheme.{u}} (M : X.Modules)
    (P : SheafOfModules.Presentation.{u} M) [P.IsFinite] :
    SheafOfModules.IsFinitePresentation.{u} M := by
  constructor
  exact ⟨P.quasicoherentData, inferInstance⟩

/-- An algebraically finitely presented module has a finitely presented actual tilde sheaf. -/
theorem tilde_isFinitePresentation (M : ModuleCat.{u} R)
    [Module.FinitePresentation R M] : SheafOfModules.IsFinitePresentation.{u} (tilde.{u} M) := by
  obtain ⟨s, hs, t, ht⟩ := Module.FinitePresentation.out (R := R) (M := M)
  let P := presentationTilde.{u} M (s : Set M) hs (t : Set (s →₀ R)) ht
  haveI : P.IsFinite := {
    isFiniteType_generators := {
      finite := by
        change Finite s
        infer_instance }
    finite_relations := by
      change Finite t
      infer_instance }
  exact isFinitePresentation_of_presentation (tilde.{u} M) P

end ArithCoh.ClosedImmersion
