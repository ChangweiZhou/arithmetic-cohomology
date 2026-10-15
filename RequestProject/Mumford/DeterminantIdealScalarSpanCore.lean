module

public import RequestProject.DRR.DetSum

/-! Determinant ideals commute with extending the scalar span inside the same
reference vector space. Verification status is recorded by source-bound receipts.
The reference basis is unchanged; no comparison scalar is introduced. -/
@[expose] public section
noncomputable section
namespace ArithCoh.Mumford
open ArithCoh.DRR

variable {R S K V : Type*} [CommRing R] [CommRing S] [Field K]
  [Algebra R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K]
  [AddCommGroup V] [Module K V] [Module R V] [Module S V]
  [IsScalarTower R K V] [IsScalarTower S K V] [IsScalarTower R S V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar extension of the original determinant ideal, computed in the
same fixed generic basis, is exactly the determinant ideal of the extended
whole lattice. No freeness or arbitrary scalar comparison is assumed. -/
theorem detIdeal_scalarSpan (b : Module.Basis ι K V) (L : Submodule R V) :
    detIdeal b (Submodule.span S (L : Set V)) =
      Submodule.span S (detIdeal b L : Set K) := by
  rw [detIdeal_span, detIdeal, Submodule.span_span_of_tower]
  congr 1
  ext x
  constructor
  · rintro ⟨w, hw, hx⟩
    exact ⟨fun i => ⟨w i, hw i⟩, hx⟩
  · rintro ⟨w, rfl⟩
    exact ⟨fun i => (w i : V), fun i => (w i).2, rfl⟩

end ArithCoh.Mumford
