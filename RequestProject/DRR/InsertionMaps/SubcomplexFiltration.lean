module

public import RequestProject.DRR.InsertionMaps.SubmoduleFiltration

/-!
# Determinant insertion for actual nested two-term subcomplexes

A differential preserving two nested pairs of integral submodules produces
all four short exact sequences of complexes and their filtration squares.
The resulting canonical insertion maps are proved coherent, with their
graded signs, from this actual subcomplex data. No cohomology exactness or
determinant identity is assumed. The generic determinant frames and the
projectivity of quotient terms needed to choose integral sections remain
explicit. This does not assert that a geometric perfect model has such a
degreewise filtration.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps.SubcomplexFiltration
open SerreLambda

variable {R M0 M1 : Type*} [CommRing R]
  [AddCommGroup M0] [Module R M0] [AddCommGroup M1] [Module R M1]
  (d : M0 →ₗ[R] M1)

/-- Restrict the actual differential to a pair of stable submodules. -/
def restrictedDifferential (N0 : Submodule R M0) (N1 : Submodule R M1)
    (hN : N0 ≤ N1.comap d) : N0 →ₗ[R] N1 where
  toFun x := ⟨d x, hN x.2⟩
  map_add' _ _ := Subtype.ext (map_add d _ _)
  map_smul' _ _ := Subtype.ext (map_smul d _ _)

variable (A0 B0 : Submodule R M0) (A1 B1 : Submodule R M1)
  (h0 : A0 ≤ B0) (h1 : A1 ≤ B1)
  (hA : A0 ≤ A1.comap d) (hB : B0 ≤ B1.comap d)

abbrev smallDifferential := restrictedDifferential d A0 A1 hA
abbrev middleDifferential := restrictedDifferential d B0 B1 hB
abbrev outerQuotientDifferential := B0.mapQ B1 d hB
abbrev totalQuotientDifferential := A0.mapQ A1 d hA

include hA in
/-- The middle differential also preserves the small submodule viewed
inside the middle one. -/
theorem inside_stable : SubmoduleFiltration.inside A0 B0 ≤
    (SubmoduleFiltration.inside A1 B1).comap (middleDifferential d B0 B1 hB) := by
  intro x hx
  exact hA hx

abbrev innerQuotientDifferential :=
  (SubmoduleFiltration.inside A0 B0).mapQ (SubmoduleFiltration.inside A1 B1)
    (middleDifferential d B0 B1 hB) (inside_stable d A0 B0 A1 B1 hA hB)

/-- The exact sequence of the two actual subcomplexes. -/
def innerSequence : ExactTwoTerm (smallDifferential d A0 A1 hA)
    (middleDifferential d B0 B1 hB) (innerQuotientDifferential d A0 B0 A1 B1 hA hB) where
  row0 := SubmoduleFiltration.smallRow A0 B0 h0
  row1 := SubmoduleFiltration.smallRow A1 B1 h1
  square_i := by ext x; rfl
  square_q := by ext x; rfl

/-- The middle subcomplex and its quotient inside the original complex. -/
def middleSequence : ExactTwoTerm (middleDifferential d B0 B1 hB) d
    (outerQuotientDifferential d B0 B1 hB) where
  row0 := submoduleExactRow B0
  row1 := submoduleExactRow B1
  square_i := by ext x; rfl
  square_q := by ext x; rfl

/-- The small subcomplex and its quotient inside the original complex. -/
def totalSequence : ExactTwoTerm (smallDifferential d A0 A1 hA) d
    (totalQuotientDifferential d A0 A1 hA) where
  row0 := submoduleExactRow A0
  row1 := submoduleExactRow A1
  square_i := by ext x; rfl
  square_q := by ext x; rfl

/-- The exact sequence between the actual quotient complexes. -/
def quotientSequence : ExactTwoTerm (innerQuotientDifferential d A0 B0 A1 B1 hA hB)
    (totalQuotientDifferential d A0 A1 hA) (outerQuotientDifferential d B0 B1 hB) where
  row0 := SubmoduleFiltration.quotientRow A0 B0 h0
  row1 := SubmoduleFiltration.quotientRow A1 B1 h1
  square_i := by
    apply LinearMap.ext
    intro x
    obtain ⟨b, rfl⟩ := (SubmoduleFiltration.inside A0 B0).mkQ_surjective x
    rfl
  square_q := by
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := A0.mkQ_surjective x
    rfl

/-- Compatibility of the four constructed degree-zero rows. -/
theorem square0 : FiltrationSquare
    (innerSequence d A0 B0 A1 B1 h0 h1 hA hB).row0
    (middleSequence d B0 B1 hB).row0
    (quotientSequence d A0 B0 A1 B1 h0 h1 hA hB).row0
    (totalSequence d A0 A1 hA).row0 :=
  SubmoduleFiltration.square A0 B0 h0

/-- Compatibility of the four constructed degree-one rows. -/
theorem square1 : FiltrationSquare
    (innerSequence d A0 B0 A1 B1 h0 h1 hA hB).row1
    (middleSequence d B0 B1 hB).row1
    (quotientSequence d A0 B0 A1 B1 h0 h1 hA hB).row1
    (totalSequence d A0 A1 hA).row1 :=
  SubmoduleFiltration.square A1 B1 h1

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]
  (a0 : IntegralDeterminantData R K A0) (a1 : IntegralDeterminantData R K A1)
  (b0 : IntegralDeterminantData R K B0) (b1 : IntegralDeterminantData R K B1)
  (c0 : IntegralDeterminantData R K (B0 ⧸ SubmoduleFiltration.inside A0 B0))
  (c1 : IntegralDeterminantData R K (B1 ⧸ SubmoduleFiltration.inside A1 B1))
  (d0 : IntegralDeterminantData R K M0) (d1 : IntegralDeterminantData R K M1)
  (e0 : IntegralDeterminantData R K (M0 ⧸ B0))
  (e1 : IntegralDeterminantData R K (M1 ⧸ B1))
  (f0 : IntegralDeterminantData R K (M0 ⧸ A0))
  (f1 : IntegralDeterminantData R K (M1 ⧸ A1))

/-- A concrete producer-consumer theorem: for actual nested subcomplexes,
the two canonical integral determinant insertions agree. All row exactness,
module-map squares, determinant products and signs are proved. -/
theorem canonicalInsertion_coherent
    [Module.Projective R (B0 ⧸ SubmoduleFiltration.inside A0 B0)]
    [Module.Projective R (B1 ⧸ SubmoduleFiltration.inside A1 B1)]
    [Module.Projective R (M0 ⧸ B0)] [Module.Projective R (M1 ⧸ B1)]
    [Module.Projective R (M0 ⧸ A0)] [Module.Projective R (M1 ⧸ A1)] :
    ((canonicalInsertionMap a0 a1 b0 b1 c0 c1
      (innerSequence d A0 B0 A1 B1 h0 h1 hA hB)).rTensor
        (LambdaLine e0.lattice e1.lattice)).trans
      (canonicalInsertionMap b0 b1 d0 d1 e0 e1 (middleSequence d B0 B1 hB)) =
    (TensorProduct.assoc R (LambdaLine a0.lattice a1.lattice)
      (LambdaLine c0.lattice c1.lattice) (LambdaLine e0.lattice e1.lattice)).trans
      (((canonicalInsertionMap c0 c1 f0 f1 e0 e1
        (quotientSequence d A0 B0 A1 B1 h0 h1 hA hB)).lTensor
          (LambdaLine a0.lattice a1.lattice)).trans
        (canonicalInsertionMap a0 a1 d0 d1 f0 f1 (totalSequence d A0 A1 hA))) := by
  apply canonicalInsertionMap_filtration
  · exact square0 d A0 B0 A1 B1 h0 h1 hA hB
  · exact square1 d A0 B0 A1 B1 h0 h1 hA hB

end ArithCoh.DRR.InsertionMaps.SubcomplexFiltration
