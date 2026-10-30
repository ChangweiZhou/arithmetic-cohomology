module

public import FaltingsChiInsertion.RequestProject_FiniteHermitian_DeterminantSum
public import RequestProject.FiniteHermitian.DeterminantMap
public import RequestProject.DRR.InsertionMaps.ExactRow
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Uncompiled preparation: actual exterior determinant of an exact vector-space row.
The map uses the original injection and quotient through `ExactRow.split`.
Auxiliary basis and splitting independence are proved, not fields of an interface.
Ordinary tensor convention; no arithmetic lattice comparison is claimed here.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean.ComplexPointInsertion

section ExteriorRows
variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {n m : ℕ}

/- A change of a genuine quotient section acts trivially on the top exterior line. -/
theorem exteriorMapEquiv_upperShear
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (u : C →ₗ[ℂ] A) :
    exteriorMapEquiv (n + m) (upperShear u) =
      LinearEquiv.refl ℂ (⋀[ℂ]^(n + m) (A × C)) := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (orderedSumBasis a c)
  change exteriorMapEquiv (n + m) (upperShear u)
      (detVector (orderedSumBasis a c)) = detVector (orderedSumBasis a c)
  rw [exteriorMapEquiv_detVector,
    detVector_change (orderedSumBasis a c) ((orderedSumBasis a c).map (upperShear u))]
  have hd : (orderedSumBasis a c).det
      ((orderedSumBasis a c).map (upperShear u)) = 1 := by
    have hs : determinantScalar (orderedSumBasis a c) (orderedSumBasis a c)
        (upperShear u) = 1 := by
      rw [orderedSumBasis, determinantScalar_reindex, determinantScalar_upperShear]
    simpa only [determinantScalar, Module.Basis.map_apply] using hs
  rw [hd, one_smul]

/- The ordered wedge map of the actual row, before changing its exterior degree. -/
def rowExteriorOfBases (a : Module.Basis (Fin n) ℂ A)
    (c : Module.Basis (Fin m) ℂ C) (E : ExactRow ℂ A B C) (s : E.Section) :
    ((⋀[ℂ]^n A) ⊗[ℂ] (⋀[ℂ]^m C)) ≃ₗ[ℂ] (⋀[ℂ]^(n + m) B) :=
  (detExteriorSum a c).symm.trans (exteriorMapEquiv (n + m) (E.split s))

theorem rowExteriorOfBases_basis_independent
    (a a' : Module.Basis (Fin n) ℂ A) (c c' : Module.Basis (Fin m) ℂ C)
    (E : ExactRow ℂ A B C) (s : E.Section) :
    rowExteriorOfBases a c E s = rowExteriorOfBases a' c' E s := by
  unfold rowExteriorOfBases
  rw [detExteriorSum_basis_independent a a' c c']

theorem rowExteriorOfBases_section_independent
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (E : ExactRow ℂ A B C) (s t : E.Section) :
    rowExteriorOfBases a c E t = rowExteriorOfBases a c E s := by
  unfold rowExteriorOfBases
  rw [E.split_change s t, exteriorMapEquiv_trans,
    exteriorMapEquiv_upperShear a c (E.sectionChange s t)]
  rfl

/- Normalization on the actual injection vectors followed by lifts of quotient vectors. -/
theorem rowExteriorOfBases_detVector
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (E : ExactRow ℂ A B C) (s : E.Section) :
    rowExteriorOfBases a c E s (detVector a ⊗ₜ[ℂ] detVector c) =
      detVector ((orderedSumBasis a c).map (E.split s)) := by
  have h := detExteriorSum_detVector a c
  rw [rowExteriorOfBases, LinearEquiv.trans_apply,
    ← h, LinearEquiv.symm_apply_apply, exteriorMapEquiv_detVector]

/- The two blocks are the ORIGINAL injection and the chosen actual quotient lifts. -/
@[simp] theorem rowAdaptedBasis_left
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (E : ExactRow ℂ A B C) (s : E.Section) (i : Fin n) :
    ((orderedSumBasis a c).map (E.split s)) (Fin.castAdd m i) = E.i (a i) := by
  rw [Module.Basis.map_apply, orderedSumBasis_castAdd, E.split_apply, map_zero, add_zero]

@[simp] theorem rowAdaptedBasis_right
    (a : Module.Basis (Fin n) ℂ A) (c : Module.Basis (Fin m) ℂ C)
    (E : ExactRow ℂ A B C) (s : E.Section) (j : Fin m) :
    ((orderedSumBasis a c).map (E.split s)) (Fin.natAdd n j) = s.1 (c j) := by
  rw [Module.Basis.map_apply, orderedSumBasis_natAdd, E.split_apply, map_zero, zero_add]

/- Equality transport of exterior degree has no scalar or frame choice. -/
def exteriorDegreeCongr (V : Type*) [AddCommGroup V] [Module ℂ V]
    {i j : ℕ} (h : i = j) : (⋀[ℂ]^i V) ≃ₗ[ℂ] (⋀[ℂ]^j V) := by
  subst j
  exact LinearEquiv.refl ℂ _

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]

omit [FiniteDimensional ℂ B] in
theorem rowFinrank (E : ExactRow ℂ A B C) (s : E.Section) :
    Module.finrank ℂ A + Module.finrank ℂ C = Module.finrank ℂ B := by
  rw [← Module.finrank_prod]
  exact (E.split s).finrank_eq

/- The genuine map between the three actual top exterior powers. -/
def rowExterior (E : ExactRow ℂ A B C) :
    ((⋀[ℂ]^(Module.finrank ℂ A) A) ⊗[ℂ]
      (⋀[ℂ]^(Module.finrank ℂ C) C)) ≃ₗ[ℂ]
      (⋀[ℂ]^(Module.finrank ℂ B) B) :=
  (rowExteriorOfBases (Module.finBasis ℂ A) (Module.finBasis ℂ C) E E.chooseSection).trans
    (exteriorDegreeCongr B (rowFinrank E E.chooseSection))

/- The displayed construction equals one using ANY actual section and ANY bases. -/
omit [FiniteDimensional ℂ B] in
theorem rowExterior_eq
    (E : ExactRow ℂ A B C)
    (a : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A)
    (c : Module.Basis (Fin (Module.finrank ℂ C)) ℂ C) (s : E.Section) :
    rowExterior E = (rowExteriorOfBases a c E s).trans
      (exteriorDegreeCongr B (rowFinrank E s)) := by
  unfold rowExterior
  rw [rowExteriorOfBases_basis_independent (Module.finBasis ℂ A) a
    (Module.finBasis ℂ C) c]
  rw [rowExteriorOfBases_section_independent a c E s E.chooseSection]

end ExteriorRows

section ImageRows
variable {A B Q C D : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup C] [Module ℂ C]
  [AddCommGroup D] [Module ℂ D]

/- First row of a five-term sequence, retaining both original arrows. -/
def firstImageRow (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] Q)
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    ExactRow ℂ A B (LinearMap.range g) where
  i := f
  q := g.rangeRestrict
  injective := hf
  surjective := g.surjective_rangeRestrict
  exact := by
    apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp hfg

/- Middle row, using the image of the ORIGINAL connecting map. -/
def middleImageRow (g : B →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] C)
    (hgδ : Function.Exact g δ) :
    ExactRow ℂ (LinearMap.range g) Q (LinearMap.range δ) where
  i := (LinearMap.range g).subtype
  q := δ.rangeRestrict
  injective := Subtype.val_injective
  surjective := δ.surjective_rangeRestrict
  exact := by
    apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]
    exact LinearMap.exact_iff.mp hgδ

/- Last row; surjectivity will be proved from supported H1 vanishing. -/
def lastImageRow (δ : Q →ₗ[ℂ] C) (h : C →ₗ[ℂ] D)
    (hδh : Function.Exact δ h) (hh : Function.Surjective h) :
    ExactRow ℂ (LinearMap.range δ) C D where
  i := (LinearMap.range δ).subtype
  q := h
  injective := Subtype.val_injective
  surjective := hh
  exact := by
    apply LinearMap.exact_iff.mpr
    rw [Submodule.range_subtype]
    exact LinearMap.exact_iff.mp hδh

end ImageRows
end ArithCoh.Archimedean.ComplexPointInsertion
