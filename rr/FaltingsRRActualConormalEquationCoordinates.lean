import FaltingsRRActualResiduePNCovariance

/-! Literal original conormal equation coordinates, needed to identify the
actual normal frame transition with the same equation determinant in residueJ.
Final consumer: intrinsic arithmetic-surface Faltings–Riemann–Roch through
original residue H0/trace-dual lattice descent and its finite norm. Narrow
source-body reuse of b461 ExtConormalFrameGeneratorCore, against existing Core. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ConormalEquationCoordinates

private def equationFamily (B : Type) [CommRing B] (rs : List B)
    (n : ℕ) (h : rs.length = n) : Fin n → B := h ▸ rs.get

private theorem equationFamily_regular {B : Type} [CommRing B] (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (h : rs.length = n) :
    RegularEquationFamily n (equationFamily B rs n h) := by
  subst n
  exact regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using hr)

private theorem equationFamily_ideal {B : Type} [CommRing B] (rs : List B)
    (n : ℕ) (h : rs.length = n) :
    familyIdeal (equationFamily B rs n h) = Ideal.ofList rs := by
  subst n
  change familyIdeal rs.get = Ideal.ofList rs
  rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]

private def equationBasis {B : Type} [CommRing B] {n : ℕ}
    (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    Module.Basis (Fin n) (B ⧸ I) I.Cotangent := by
  subst I
  exact regularConormalBasis f hf

private theorem equationBasis_apply {B : Type} [CommRing B] {n : ℕ}
    (f : Fin n → B) (hf : RegularEquationFamily n f)
    (I : Ideal B) (hI : familyIdeal f = I) (b : Fin n) :
    equationBasis f hf I hI b =
      I.toCotangent ⟨f b,hI ▸ (familyEquation f b).property⟩ := by
  subst I
  simp only [equationBasis,regularConormalBasis,Module.Basis.mk_apply,familyClass,familyEquation]

private theorem listBasis_eq {B : Type} [CommRing B] (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (hn : rs.length = n)
    (I : Ideal B) (hI : Ideal.ofList rs = I) :
    (show Module.Basis (Fin n) (B ⧸ I) I.Cotangent from by
      rw [← hI]
      exact (listConormalBasis rs hr).reindex (finCongr hn)) =
      equationBasis (equationFamily B rs n hn)
        (equationFamily_regular rs hr n hn) I
        ((equationFamily_ideal rs n hn).trans hI) := by
  subst I
  subst n
  simp only [finCongr_refl,Module.Basis.reindex_refl]
  apply eq_of_heq
  unfold listConormalBasis equationBasis
  simp only [equationFamily,Eq.mp,Eq.mpr,eqRec_heq_iff_heq,heq_eqRec_iff_heq]
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
open ResidueJacobianCoordinates

/-- The original arithmetic conormal basis takes the SAME original equation
class used in residueJ to its literal ordered coordinate vector. -/
theorem actualConormalBasis_equation_repr (j : C.regularImmersion.ι) (b : Fin C.codimension) :
    (C.regularImmersion.conormalBasis j).repr
      ((C.regularImmersion.ideal j).toCotangent
        ⟨residueAtlasEquationFamily C j b, by
          have hI : familyIdeal (equationFamily _ (C.regularImmersion.equations j)
              C.codimension (C.regularImmersion.length j)) = C.regularImmersion.ideal j :=
            (equationFamily_ideal (C.regularImmersion.equations j) C.codimension
              (C.regularImmersion.length j)).trans (C.regularImmersion.generates j)
          exact hI ▸ (Ideal.subset_span ⟨b,rfl⟩)⟩) = Finsupp.single b 1 := by
  have h := listBasis_eq (C.regularImmersion.equations j) (C.regularImmersion.regular j)
    C.codimension (C.regularImmersion.length j) (C.regularImmersion.ideal j)
    (C.regularImmersion.generates j)
  change C.regularImmersion.conormalBasis j = _ at h
  rw [h]
  rw [← equationBasis_apply]
  exact Module.Basis.repr_self _ _

end ConormalEquationCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
