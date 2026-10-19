module

public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorExactRows
public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration
public import RequestProject.DRR.InsertionMaps.Naturality

/-!
# Naturality of the original exact-row exterior map

The only compatibility hypotheses are the commuting injection and projection
squares of the underlying vector spaces. The published DRR transportedSection
and split_naturality supply the original section and splitting comparison;
the existing ordered adapted-basis normalization proves the exterior square. Finrank changes use equality transport, with no scalar choice.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean.ComplexPointInsertion

section TopTransport

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Actual exterior transport, with its rank equality displayed. -/
def topExteriorTransport (e : V ≃ₗ[ℂ] W) : TopExterior V ≃ₗ[ℂ] TopExterior W :=
  (exteriorMapEquiv (Module.finrank ℂ V) e).trans
    (exteriorDegreeCongr W e.finrank_eq)

/-- Transport of the ordered generator requires no determinant frame. -/
theorem topExteriorTransport_topDetVector {n : ℕ}
    (e : V ≃ₗ[ℂ] W) (b : Module.Basis (Fin n) ℂ V) :
    topExteriorTransport e (topDetVector b) = topDetVector (b.map e) := by
  have hn := basisLength_eq_finrank b
  subst n
  change exteriorDegreeCongr W e.finrank_eq
      (exteriorMapEquiv (Module.finrank ℂ V) e (detVector b)) =
    exteriorDegreeCongr W e.finrank_eq (detVector (b.map e))
  rw [exteriorMapEquiv_detVector]

end TopTransport

section RowTransport

variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup B'] [Module ℂ B'] [AddCommGroup C'] [Module ℂ C']
  (E : ExactRow ℂ A B C) (E' : ExactRow ℂ A' B' C')
  (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B') (eC : C ≃ₗ[ℂ] C')
  (hi : eB.toLinearMap.comp E.i = E'.i.comp eA.toLinearMap)
  (hq : eC.toLinearMap.comp E.q = E'.q.comp eB.toLinearMap)

include hi hq

/-- The injection block and quotient-lift block are carried to the same ordered
adapted basis, before passing to exterior powers. -/
theorem rowTransport_adaptedBasis {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (s : E.Section) :
    (((orderedSumBasis a c).map (E.split s)).map eB) =
      (orderedSumBasis (a.map eA) (c.map eC)).map
        (E'.split (transportedSection E E' eB eC hq.symm s)) := by
  rw [orderedSumBasis_map_prod_trans]
  apply DFunLike.ext
  intro i
  simpa only [Module.Basis.map_apply, LinearEquiv.trans_apply] using
    LinearEquiv.congr_fun (split_naturality E E' eA eB eC hi hq.symm s)
      (orderedSumBasis a c i)

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
  [FiniteDimensional ℂ A'] [FiniteDimensional ℂ B'] [FiniteDimensional ℂ C']

/-- Sign-free naturality of the original row exterior map. Its only premises
are the two original linear-map squares, not an exterior compatibility. -/
theorem rowExterior_naturality :
    (rowExterior E).trans (topExteriorTransport eB) =
      (TensorProduct.congr (topExteriorTransport eA) (topExteriorTransport eC)).trans
        (rowExterior E') := by
  let a := Module.finBasis ℂ A
  let c := Module.finBasis ℂ C
  let s := E.chooseSection
  let t := transportedSection E E' eB eC hq.symm s
  have hgen :
      topExteriorTransport eB
          (rowExterior E (topDetVector a ⊗ₜ[ℂ] topDetVector c)) =
        rowExterior E'
          (topExteriorTransport eA (topDetVector a) ⊗ₜ[ℂ]
            topExteriorTransport eC (topDetVector c)) := by
    rw [rowExterior_topDetVector E a c s,
      topExteriorTransport_topDetVector,
      topExteriorTransport_topDetVector,
      topExteriorTransport_topDetVector,
      rowExterior_topDetVector E' (a.map eA) (c.map eC) t]
    exact congrArg topDetVector (rowTransport_adaptedBasis E E' eA eB eC hi hq a c s)
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  obtain ⟨r, rfl⟩ := topDetVector_spans a x
  obtain ⟨t, rfl⟩ := topDetVector_spans c y
  simpa only [LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    TensorProduct.congr_tmul, TensorProduct.smul_tmul_smul, map_smul] using
    congrArg (fun z : TopExterior B' => (r * t) • z) hgen

theorem rowExterior_naturality_tmul (x : TopExterior A) (y : TopExterior C) :
    topExteriorTransport eB (rowExterior E (x ⊗ₜ[ℂ] y)) =
      rowExterior E' (topExteriorTransport eA x ⊗ₜ[ℂ] topExteriorTransport eC y) := by
  have H := congrArg (fun F => F (x ⊗ₜ[ℂ] y))
    (rowExterior_naturality E E' eA eB eC hi hq)
  simpa only [LinearEquiv.trans_apply, TensorProduct.congr_tmul] using H

end RowTransport

end ArithCoh.Archimedean.ComplexPointInsertion
