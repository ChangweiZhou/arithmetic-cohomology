module

public import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore

/-!
# Transport of insertion under actual integral isomorphisms

An isomorphism of exact rows transports the integral section and splitting.
Transporting the generic bases along those same maps preserves the literal
determinant lattices and the row determinant scalar. No class equality is
used to select an isomorphism.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

section Rows
variable {R : Type*} [CommRing R]
  {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  (E : ExactRow R A B C) (E' : ExactRow R A' B' C')
  (α : A ≃ₗ[R] A') (β : B ≃ₗ[R] B') (γ : C ≃ₗ[R] C')
  (hi : β.toLinearMap ∘ₗ E.i = E'.i ∘ₗ α.toLinearMap)
  (hq : E'.q ∘ₗ β.toLinearMap = γ.toLinearMap ∘ₗ E.q)

include hq in
def transportedSection (s : E.Section) : E'.Section :=
  ⟨β.toLinearMap ∘ₗ s.1 ∘ₗ γ.symm.toLinearMap, by
    ext c
    change E'.q (β (s.1 (γ.symm c))) = c
    have hs : E.q (s.1 (γ.symm c)) = γ.symm c := LinearMap.congr_fun s.2 _
    rw [show E'.q (β (s.1 (γ.symm c))) = γ (E.q (s.1 (γ.symm c))) from
      LinearMap.congr_fun hq _, hs, LinearEquiv.apply_symm_apply]⟩

include hi in
/-- Equality of the actual integral splittings in an isomorphism of rows. -/
theorem split_naturality (s : E.Section) :
    (E.split s).trans β = (α.prodCongr γ).trans
      (E'.split (transportedSection E E' β γ hq s)) := by
  apply LinearEquiv.ext
  rintro ⟨a,c⟩
  change β (E.i a + s.1 c) = E'.i (α a) + β (s.1 (γ.symm (γ c)))
  rw [map_add, LinearEquiv.symm_apply_apply]
  exact congrArg (· + β (s.1 c)) (LinearMap.congr_fun hi a)

end Rows

section Generic
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A']
  [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']

theorem genericEquiv_lattices (β : B ≃ₗ[R] B') :
    (canLattice R K B).map ((baseChangeEquiv (K := K) β).toLinearMap.restrictScalars R) =
      canLattice R K B' := by
  ext z
  constructor
  · rintro ⟨x,⟨b,hb⟩,h⟩
    change 1 ⊗ₜ[R] b = x at hb
    subst x
    exact ⟨β b, by simpa [baseChangeEquiv] using h⟩
  · rintro ⟨b,hb⟩
    change 1 ⊗ₜ[R] b = z at hb
    subst z
    exact ⟨1 ⊗ₜ[R] β.symm b, ⟨_,rfl⟩, by simp [baseChangeEquiv]⟩

/-- Transporting both lattice and basis preserves the same coordinate ideal. -/
def mapDeterminantData (b : IntegralDeterminantData R K B) (β : B ≃ₗ[R] B') :
    IntegralDeterminantData R K B' where
  rank := b.rank
  basis := b.basis.map (baseChangeEquiv (K := K) β)
  lattice := b.lattice
  lattice_eq := by
    rw [← genericEquiv_lattices β, detIdeal_map_basis]
    exact b.lattice_eq

theorem genericSplit_naturality (E : ExactRow R A B C) (E' : ExactRow R A' B' C')
    (α : A ≃ₗ[R] A') (β : B ≃ₗ[R] B') (γ : C ≃ₗ[R] C')
    (hi : β.toLinearMap ∘ₗ E.i = E'.i ∘ₗ α.toLinearMap)
    (hq : E'.q ∘ₗ β.toLinearMap = γ.toLinearMap ∘ₗ E.q) (s : E.Section) :
    (genericRowSplit (K := K) (E.split s)).trans (baseChangeEquiv (K := K) β) =
      ((baseChangeEquiv (K := K) α).prodCongr (baseChangeEquiv (K := K) γ)).trans
        (genericRowSplit (K := K) (E'.split (transportedSection E E' β γ hq s))) := by
  have h (k : K) (a : A) (c : C) := congrArg (fun b => k ⊗ₜ[R] b)
    (LinearEquiv.congr_fun (split_naturality E E' α β γ hi hq s) (a,c))
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    have hh : baseChangeEquiv (K := K) β
      (genericRowSplit (K := K) (E.split s) (k ⊗ₜ[R] a, k ⊗ₜ[R] (0 : C))) =
      genericRowSplit (K := K) (E'.split (transportedSection E E' β γ hq s))
        (k ⊗ₜ[R] α a, k ⊗ₜ[R] γ (0 : C)) := by
      rw [genericRowSplit_tmul, genericRowSplit_tmul]
      simpa [baseChangeEquiv] using h k a (0 : C)
    simpa [baseChangeEquiv] using hh
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    have hh : baseChangeEquiv (K := K) β
      (genericRowSplit (K := K) (E.split s) (k ⊗ₜ[R] (0 : A), k ⊗ₜ[R] c)) =
      genericRowSplit (K := K) (E'.split (transportedSection E E' β γ hq s))
        (k ⊗ₜ[R] α (0 : A), k ⊗ₜ[R] γ c) := by
      rw [genericRowSplit_tmul, genericRowSplit_tmul]
      simpa [baseChangeEquiv] using h k (0 : A) c
    simpa [baseChangeEquiv] using hh

theorem finProdBasis_map {V W V' W' : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    {m n : ℕ} (a : Module.Basis (Fin m) K V) (c : Module.Basis (Fin n) K W)
    (α : V ≃ₗ[K] V') (γ : W ≃ₗ[K] W') :
    finProdBasis (a.map α) (c.map γ) = (finProdBasis a c).map (α.prodCongr γ) := by
  apply DFunLike.ext
  intro i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp [finProdBasis, Module.Basis.map_apply]

/-- This is literal scalar invariance in transported integral frames. -/
theorem rowScalar_naturality (a : IntegralDeterminantData R K A)
    (b : IntegralDeterminantData R K B) (c : IntegralDeterminantData R K C)
    (E : ExactRow R A B C) (E' : ExactRow R A' B' C')
    (α : A ≃ₗ[R] A') (β : B ≃ₗ[R] B') (γ : C ≃ₗ[R] C')
    (hi : β.toLinearMap ∘ₗ E.i = E'.i ∘ₗ α.toLinearMap)
    (hq : E'.q ∘ₗ β.toLinearMap = γ.toLinearMap ∘ₗ E.q) (s : E.Section) :
    rowScalar (mapDeterminantData a α) (mapDeterminantData b β) (mapDeterminantData c γ)
      E' (transportedSection E E' β γ hq s) = rowScalar a b c E s := by
  let e := (baseChangeEquiv (K := K) α).prodCongr (baseChangeEquiv (K := K) γ)
  have hn := genericSplit_naturality (K := K) E E' α β γ hi hq s
  unfold rowScalar determinantScalar
  change (b.basis.map (baseChangeEquiv (K := K) β)).det
    (fun i => genericRowSplit (K := K) (E'.split (transportedSection E E' β γ hq s))
      (((finProdBasis (a.basis.map (baseChangeEquiv (K := K) α))
        (c.basis.map (baseChangeEquiv (K := K) γ))).reindex
          (finCongr (rowRankEquality a b c E s))) i)) = _
  rw [finProdBasis_map, Module.Basis.det_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Module.Basis.reindex_apply, Module.Basis.map_apply]
  have h := LinearEquiv.congr_fun hn ((finProdBasis a.basis c.basis)
    ((finCongr (rowRankEquality a b c E s)).symm i))
  exact (LinearEquiv.symm_apply_eq (baseChangeEquiv (K := K) β)).mpr h.symm

variable [FaithfulSMul R K]

/-- Equality of the actual determinant-module maps in transported bases,
for every section of the target exact row. -/
theorem rowDeterminantMap_naturality (a : IntegralDeterminantData R K A)
    (b : IntegralDeterminantData R K B) (c : IntegralDeterminantData R K C)
    (E : ExactRow R A B C) (E' : ExactRow R A' B' C')
    (α : A ≃ₗ[R] A') (β : B ≃ₗ[R] B') (γ : C ≃ₗ[R] C')
    (hi : β.toLinearMap ∘ₗ E.i = E'.i ∘ₗ α.toLinearMap)
    (hq : E'.q ∘ₗ β.toLinearMap = γ.toLinearMap ∘ₗ E.q)
    (s : E.Section) (t : E'.Section) :
    rowDeterminantMap (mapDeterminantData a α) (mapDeterminantData b β)
      (mapDeterminantData c γ) E' t = rowDeterminantMap a b c E s := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change rowScalar (mapDeterminantData a α) (mapDeterminantData b β) (mapDeterminantData c γ)
    E' t * (Submodule.tensorEquivMul a.lattice c.lattice x : K) =
    rowScalar a b c E s * (Submodule.tensorEquivMul a.lattice c.lattice x : K)
  rw [rowScalar_section_independent (mapDeterminantData a α) (mapDeterminantData b β)
      (mapDeterminantData c γ) E' (transportedSection E E' β γ hq s) t,
    rowScalar_naturality a b c E E' α β γ hi hq s]

end Generic
end ArithCoh.DRR.InsertionMaps
