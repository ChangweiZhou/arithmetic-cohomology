module

public import RequestProject.ClosedImmersion.SchemeClosedEmbeddingCohomologyCore

public import RequestProject.ClosedImmersion.ClosedEmbeddingCohomologyCore

public import RequestProject.ClosedImmersion.ExactPushforward
public import RequestProject.ClosedImmersion.DerivedAdjunction
public import RequestProject.ClosedImmersion.PushforwardSectionsCore
public import RequestProject.SheafCohomology.H0SectionsCore
public import RequestProject.ClosedImmersion.PushforwardSections
public import RequestProject.SheafCohomology.H0Sections

/-! All-degree transport for Mathlib's actual Ext-based sheaf cohomology along
closed embeddings. Exactness and genuine injective preservation are supplied by
`ExactPushforward`; the comparison localizes the actual inverse/direct-image adjunction. -/

@[expose] public section
noncomputable section
universe u

set_option synthInstance.maxHeartbeats 5000
set_option maxErrors 10

namespace ArithCoh.ClosedImmersion
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

local instance derivedTransportInst1 (Z : Type u) [TopologicalSpace Z] :
    HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := Opens.grothendieckTopology Z) (D := AddCommGrpCat.{u})

local instance derivedTransportInst2 (Z : Type u) [TopologicalSpace Z] :
    HasWeakSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance derivedTransportInst3 (X : TopCat.{u}) : Abelian (X.Sheaf AddCommGrpCat.{u}) :=
  CategoryTheory.sheafIsAbelian (J := Opens.grothendieckTopology X)
    (D := AddCommGrpCat.{u})

local instance derivedTransportInst4 (Z : TopCat.{u}) : HasExt.{u} (Z.Sheaf AddCommGrpCat.{u}) :=
  inferInstanceAs (HasExt.{u} (CategoryTheory.Sheaf (Opens.grothendieckTopology Z)
    AddCommGrpCat.{u}))

variable {X Y : TopCat.{u}} (f : X ⟶ Y)


end ArithCoh.ClosedImmersion
