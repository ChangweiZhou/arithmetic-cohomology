module

public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorRowNaturality
public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionCore

/-!
# Naturality of the actual five-term exterior insertion

The only compatibility premises are the original linear-map squares. The three
row exterior squares are theorems, and the two image equivalences are restrictions
of the given cohomology equivalences via Mathlib's `LinearEquiv.submoduleMap`.
All symmetry is ordinary tensor symmetry, so this naturality square has no sign.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean.ComplexPointInsertion

section CohomologyTransport
variable {A0 A1 A0' A1' : Type*}
  [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup A0'] [Module ℂ A0'] [AddCommGroup A1'] [Module ℂ A1']

/-- Covariant H0 and inverse-dual H1 transport on the actual exterior line. -/
def cohomologyExteriorTransport (e0 : A0 ≃ₗ[ℂ] A0') (e1 : A1 ≃ₗ[ℂ] A1') :
    CohomologyLine A0 A1 ≃ₗ[ℂ] CohomologyLine A0' A1' :=
  TensorProduct.congr (topExteriorTransport e0) (topExteriorTransport e1).symm.dualMap

@[simp] theorem cohomologyExteriorTransport_tmul
    (e0 : A0 ≃ₗ[ℂ] A0') (e1 : A1 ≃ₗ[ℂ] A1')
    (a : TopExterior A0) (φ : Module.Dual ℂ (TopExterior A1)) :
    cohomologyExteriorTransport e0 e1 (a ⊗ₜ[ℂ] φ) =
      topExteriorTransport e0 a ⊗ₜ[ℂ] (topExteriorTransport e1).symm.dualMap φ :=
  TensorProduct.congr_tmul _ _ _ _
end CohomologyTransport

section Rows
variable {A0 B0 Q A1 B1 U V A0' B0' Q' A1' B1' U' V' : Type*}
  [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
  [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
  [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup A0'] [Module ℂ A0'] [FiniteDimensional ℂ A0']
  [AddCommGroup B0'] [Module ℂ B0'] [FiniteDimensional ℂ B0']
  [AddCommGroup Q'] [Module ℂ Q'] [FiniteDimensional ℂ Q']
  [AddCommGroup A1'] [Module ℂ A1'] [FiniteDimensional ℂ A1']
  [AddCommGroup B1'] [Module ℂ B1'] [FiniteDimensional ℂ B1']
  [AddCommGroup U'] [Module ℂ U'] [FiniteDimensional ℂ U']
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  (F : ExactRow ℂ A0 B0 U) (M : ExactRow ℂ U Q V) (L : ExactRow ℂ V A1 B1)
  (F' : ExactRow ℂ A0' B0' U') (M' : ExactRow ℂ U' Q' V')
  (L' : ExactRow ℂ V' A1' B1')
  (eA0 : A0 ≃ₗ[ℂ] A0') (eB0 : B0 ≃ₗ[ℂ] B0') (eQ : Q ≃ₗ[ℂ] Q')
  (eA1 : A1 ≃ₗ[ℂ] A1') (eB1 : B1 ≃ₗ[ℂ] B1')
  (eU : U ≃ₗ[ℂ] U') (eV : V ≃ₗ[ℂ] V')
  (hFi : eB0.toLinearMap.comp F.i = F'.i.comp eA0.toLinearMap)
  (hFq : eU.toLinearMap.comp F.q = F'.q.comp eB0.toLinearMap)
  (hMi : eQ.toLinearMap.comp M.i = M'.i.comp eU.toLinearMap)
  (hMq : eV.toLinearMap.comp M.q = M'.q.comp eQ.toLinearMap)
  (hLi : eA1.toLinearMap.comp L.i = L'.i.comp eV.toLinearMap)
  (hLq : eB1.toLinearMap.comp L.q = L'.q.comp eA1.toLinearMap)

include hFi hFq hMi hMq hLi hLq

/-- Three original exact-row diagrams imply five-term determinant naturality.
The H1 inverse dual and exterior rank casts are retained explicitly. -/
theorem fiveTermExteriorMap_naturality :
    (fiveTermExteriorMap (rowExterior F) (rowExterior M) (rowExterior L)).trans
        (cohomologyExteriorTransport eB0 eB1) =
      (TensorProduct.congr (cohomologyExteriorTransport eA0 eA1)
        (topExteriorTransport eQ)).trans
          (fiveTermExteriorMap (rowExterior F') (rowExterior M') (rowExterior L')) := by
  let P := TensorProduct.congr (LinearEquiv.refl ℂ (CohomologyLine A0 A1))
    (rowExterior M)
  apply LinearEquiv.toLinearMap_injective
  apply (LinearMap.cancel_right P.surjective).mp
  apply TensorProduct.ext_fourfold'
  intro a φ u v
  change cohomologyExteriorTransport eB0 eB1
      (fiveTermExteriorMap (rowExterior F) (rowExterior M) (rowExterior L)
        ((a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] rowExterior M (u ⊗ₜ[ℂ] v))) =
    fiveTermExteriorMap (rowExterior F') (rowExterior M') (rowExterior L')
      (cohomologyExteriorTransport eA0 eA1 (a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ]
        topExteriorTransport eQ (rowExterior M (u ⊗ₜ[ℂ] v)))
  rw [fiveTermExteriorMap_tmul, cohomologyExteriorTransport_tmul,
    cohomologyExteriorTransport_tmul,
    rowExterior_naturality_tmul M M' eU eQ eV hMi hMq,
    fiveTermExteriorMap_tmul,
    rowExterior_naturality_tmul F F' eA0 eB0 eU hFi hFq]
  congr 1
  apply LinearMap.ext
  intro d
  change φ (rowExterior L (v ⊗ₜ[ℂ] (topExteriorTransport eB1).symm d)) =
    φ ((topExteriorTransport eA1).symm
      (rowExterior L' (topExteriorTransport eV v ⊗ₜ[ℂ] d)))
  apply congrArg φ
  apply (topExteriorTransport eA1).injective
  rw [LinearEquiv.apply_symm_apply,
    rowExterior_naturality_tmul L L' eV eA1 eB1 hLi hLq,
    LinearEquiv.apply_symm_apply]

end Rows

section RangeTransport
variable {A B A' B' : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup A'] [Module ℂ A'] [AddCommGroup B'] [Module ℂ B']

/-- The range equality follows from the original arrow square and surjectivity
of the source equivalence. -/
theorem map_range_eq_of_square (f : A →ₗ[ℂ] B) (f' : A' →ₗ[ℂ] B')
    (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B')
    (h : eB.toLinearMap.comp f = f'.comp eA.toLinearMap) :
    (LinearMap.range f).map eB.toLinearMap = LinearMap.range f' := by
  apply Submodule.ext
  intro y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, hxy⟩
    exact ⟨eA a, (LinearMap.congr_fun h a).symm.trans ((congrArg eB ha).trans hxy)⟩
  · rintro ⟨a', ha'⟩
    refine ⟨f (eA.symm a'), ⟨eA.symm a', rfl⟩, ?_⟩
    exact (LinearMap.congr_fun h (eA.symm a')).trans
      ((congrArg f' (eA.apply_symm_apply a')).trans ha')

/-- Reuse Mathlib's submodule equivalence for the actual image subspaces. -/
def rangeEquivOfSquare (f : A →ₗ[ℂ] B) (f' : A' →ₗ[ℂ] B')
    (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B')
    (h : eB.toLinearMap.comp f = f'.comp eA.toLinearMap) :
    LinearMap.range f ≃ₗ[ℂ] LinearMap.range f' :=
  (eB.submoduleMap (LinearMap.range f)).trans
    (LinearEquiv.ofEq _ _ (map_range_eq_of_square f f' eA eB h))

@[simp] theorem rangeEquivOfSquare_val
    (f : A →ₗ[ℂ] B) (f' : A' →ₗ[ℂ] B')
    (eA : A ≃ₗ[ℂ] A') (eB : B ≃ₗ[ℂ] B')
    (h : eB.toLinearMap.comp f = f'.comp eA.toLinearMap)
    (x : LinearMap.range f) :
    (rangeEquivOfSquare f f' eA eB h x : B') = eB x := rfl
end RangeTransport

section ImageNaturality
variable {A0 B0 Q A1 B1 A0' B0' Q' A1' B1' : Type*}
  [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
  [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
  [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
  [AddCommGroup A0'] [Module ℂ A0'] [FiniteDimensional ℂ A0']
  [AddCommGroup B0'] [Module ℂ B0'] [FiniteDimensional ℂ B0']
  [AddCommGroup Q'] [Module ℂ Q'] [FiniteDimensional ℂ Q']
  [AddCommGroup A1'] [Module ℂ A1'] [FiniteDimensional ℂ A1']
  [AddCommGroup B1'] [Module ℂ B1'] [FiniteDimensional ℂ B1']

/-- The canonical image insertion is natural under the four original arrow
squares. Images, their equivalences and all determinant maps are constructed. -/
theorem imageFiveTermInsertion_naturality
    (f : A0 →ₗ[ℂ] B0) (q : B0 →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A1) (h : A1 →ₗ[ℂ] B1)
    (f' : A0' →ₗ[ℂ] B0') (q' : B0' →ₗ[ℂ] Q')
    (δ' : Q' →ₗ[ℂ] A1') (h' : A1' →ₗ[ℂ] B1')
    (hf : Function.Injective f) (hfq : Function.Exact f q)
    (hqδ : Function.Exact q δ) (hδh : Function.Exact δ h) (hh : Function.Surjective h)
    (hf' : Function.Injective f') (hfq' : Function.Exact f' q')
    (hqδ' : Function.Exact q' δ') (hδh' : Function.Exact δ' h')
    (hh' : Function.Surjective h')
    (eA0 : A0 ≃ₗ[ℂ] A0') (eB0 : B0 ≃ₗ[ℂ] B0') (eQ : Q ≃ₗ[ℂ] Q')
    (eA1 : A1 ≃ₗ[ℂ] A1') (eB1 : B1 ≃ₗ[ℂ] B1')
    (sf : eB0.toLinearMap.comp f = f'.comp eA0.toLinearMap)
    (sq : eQ.toLinearMap.comp q = q'.comp eB0.toLinearMap)
    (sδ : eA1.toLinearMap.comp δ = δ'.comp eQ.toLinearMap)
    (sh : eB1.toLinearMap.comp h = h'.comp eA1.toLinearMap) :
    (imageFiveTermInsertion f q δ h hf hfq hqδ hδh hh).trans
        (cohomologyExteriorTransport eB0 eB1) =
      (TensorProduct.congr (cohomologyExteriorTransport eA0 eA1)
        (topExteriorTransport eQ)).trans
          (imageFiveTermInsertion f' q' δ' h' hf' hfq' hqδ' hδh' hh') := by
  let eU := rangeEquivOfSquare q q' eB0 eQ sq
  let eV := rangeEquivOfSquare δ δ' eQ eA1 sδ
  apply fiveTermExteriorMap_naturality
    (firstImageRow f q hf hfq) (middleImageRow q δ hqδ) (lastImageRow δ h hδh hh)
    (firstImageRow f' q' hf' hfq') (middleImageRow q' δ' hqδ')
    (lastImageRow δ' h' hδh' hh') eA0 eB0 eQ eA1 eB1 eU eV
  · exact sf
  · apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact LinearMap.congr_fun sq b
  · apply LinearMap.ext
    intro u
    rfl
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun sδ x
  · apply LinearMap.ext
    intro v
    rfl
  · exact sh
end ImageNaturality

end ArithCoh.Archimedean.ComplexPointInsertion
