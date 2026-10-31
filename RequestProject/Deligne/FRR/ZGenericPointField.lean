import RequestProject.Deligne.FRR.ZGenericFibreResidue
import RequestProject.Deligne.FRR.ZGeomIrredPoint

/-! # The function field of `X` as the generic residue field of `X_K` (worker wF1, row Z15 (b))

`R` a domain, `K = Frac R`, `f : X ⟶ Spec R`, `X` integral, `X_K` irreducible.
* `frrZ_genericFibre_generic`: `ι` maps the generic point `η` of `X_K` to the generic point of `X`.
* `frrZ_stalk_generic_bijective`, `frrZ_residue_bijective_of_isField`.
* **`frrZFunctionFieldResidue : K(X) ≃ₐ[K] κ(η)`** (`K` on `K(X)` by `IsFractionRing.lift` of an injective
  `c : R → K(X)` factoring through the stalks, as FRR's `frrZConstAlgebraK`; on `κ(η)` by `frrZGenResK`,
  i.e. `Spec κ(η) → X_K → Spec K`).
* **`frrZ_functionField_tensor_isDomain`** ((iv-b)): `K'/K` finite separable and `X_K ×_K K'` irreducible
  ⇒ `K(X) ⊗_K K'` is a domain (`ZGeomIrredPoint`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- **The generic point of `X_K` maps to the generic point of `X`** (`X` integral, `X_K` irreducible). -/
theorem frrZ_genericFibre_generic [IsIntegral X] [IrreducibleSpace (frrZGenFib K f)] :
    frrZGenFibι K f (genericPoint (frrZGenFib K f)) = genericPoint X := by
  set η := genericPoint (frrZGenFib K f)
  have hgen : f (genericPoint X) = frrZBot := by
    have hsp := ((genericPoint_spec X).specializes (Set.mem_univ (frrZGenFibι K f η))).map
      f.continuous
    rw [frrZ_genericFibre_over] at hsp
    apply PrimeSpectrum.ext
    exact le_antisymm ((PrimeSpectrum.le_iff_specializes _ _).mpr hsp) bot_le
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range (frrZGenFibι K f) := by
    rw [frrZ_genericFibre_range]; exact hgen
  have hemb := (frrZGenFibι K f).isEmbedding
  have hzgen : IsGenericPoint z ⊤ := by
    rw [isGenericPoint_iff_specializes]
    intro w
    refine ⟨fun _ => trivial, fun _ => hemb.isInducing.specializes_iff.mp ?_⟩
    rw [hz]; exact (genericPoint_spec X).specializes (Set.mem_univ _)
  rw [← hz, hzgen.eq (genericPoint_spec (frrZGenFib K f))]

/-- At the generic point, `O_{X,y} → K(X)` is bijective. -/
theorem frrZ_stalk_generic_bijective [IsIntegral X] (y : X) (hy : y = genericPoint X) :
    Function.Bijective (algebraMap (X.presheaf.stalk y) X.functionField) := by
  have h : ∀ h' : genericPoint X ⤳ y, Function.Bijective (X.presheaf.stalkSpecializes h').hom := by
    subst hy
    intro h'
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    exact Function.bijective_id
  exact h _

/-- The residue map of a local ring that is a field is bijective. -/
theorem frrZ_residue_bijective_of_isField (O : Type u) [CommRing O] [IsLocalRing O] (h : IsField O) :
    Function.Bijective (IsLocalRing.residue O) := by
  refine ⟨?_, IsLocalRing.residue_surjective⟩
  rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue]
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mp h

/-- `K` on `κ(η)` (`η` the generic point of `X_K`) through `Spec κ(η) → X_K → Spec K`. -/
def frrZGenResK [IrreducibleSpace (frrZGenFib K f)] : CommRingCat.of K ⟶
    (frrZGenFib K f).residueField (genericPoint (frrZGenFib K f)) :=
  Spec.preimage ((frrZGenFib K f).fromSpecResidueField (genericPoint (frrZGenFib K f)) ≫
    pullback.snd f (frrZGenBase K))

/-- **`K(X) ≃ₐ[K] κ(η)`**: the function field of `X`, with the constants `K = Frac R → K(X)` of any
injective `c : R → K(X)` factoring through the stalks, is the residue field of `X_K` at its generic point. -/
def frrZFunctionFieldResidue [IsIntegral X] [IrreducibleSpace (frrZGenFib K f)]
    (c : R →+* X.functionField) (hc : Function.Injective c)
    (hcb : ∀ y r, c r = algebraMap (X.presheaf.stalk y) X.functionField (frrZBaseGerm f y r)) :
    letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
    letI := (frrZGenResK K f).hom.toAlgebra
    X.functionField ≃ₐ[K] (frrZGenFib K f).residueField (genericPoint (frrZGenFib K f)) :=
  letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
  letI := (frrZGenResK K f).hom.toAlgebra
  let η := genericPoint (frrZGenFib K f)
  let hy0 := frrZ_genericFibre_over_bot f K η
  letI : Algebra K (X.presheaf.stalk (frrZGenFibι K f η)) :=
    (frrZStalkK f K (frrZGenFibι K f η) hy0).toAlgebra
  haveI := frrZStalkK_isScalarTower f K (frrZGenFibι K f η) hy0 c hc (hcb _)
  let e1 := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K (X.presheaf.stalk (frrZGenFibι K f η))
    X.functionField) (frrZ_stalk_generic_bijective _ (frrZ_genericFibre_generic K f))
  have hO : IsField (X.presheaf.stalk (frrZGenFibι K f η)) :=
    MulEquiv.isField (Field.toIsField X.functionField) e1.toMulEquiv
  let e2 := AlgEquiv.ofBijective (IsScalarTower.toAlgHom K (X.presheaf.stalk (frrZGenFibι K f η))
    (IsLocalRing.ResidueField (X.presheaf.stalk (frrZGenFibι K f η))))
    (frrZ_residue_bijective_of_isField _ hO)
  e1.symm.trans (e2.trans (frrZResidueAlgEquiv f K η (frrZGenResK K f) (Spec.map_preimage _)))

/-- **(iv-b) `K(X) ⊗_K K'` is a domain** for `K'/K` finite separable, when `X_K` and `X_K ×_K K'` are
irreducible (geometric irreducibility of `X_K`). -/
theorem frrZ_functionField_tensor_isDomain [IsIntegral X] [IrreducibleSpace (frrZGenFib K f)]
    (c : R →+* X.functionField) (hc : Function.Injective c)
    (hcb : ∀ y r, c r = algebraMap (X.presheaf.stalk y) X.functionField (frrZBaseGerm f y r))
    (K' : Type u) [Field K'] [Algebra K K'] [FiniteDimensional K K'] [Algebra.IsSeparable K K']
    [IrreducibleSpace (frrZBCK' (K' := K') (pullback.snd f (frrZGenBase (R := R) K)))] :
    letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
    IsDomain (X.functionField ⊗[K] K') := by
  letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
  letI := (frrZGenResK K f).hom.toAlgebra
  haveI : IsDomain ((frrZGenFib K f).residueField (genericPoint (frrZGenFib K f)) ⊗[K] K') :=
    frrZ_isDomain_of_unique_prime (frrZ_genericResidue_unique_prime
      (pullback.snd f (frrZGenBase K)) (Spec.map_preimage _).symm)
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.congr (frrZFunctionFieldResidue K f c hc hcb) AlgEquiv.refl).toRingHom
    (Algebra.TensorProduct.congr (frrZFunctionFieldResidue K f c hc hcb) AlgEquiv.refl).injective

end ArithCoh.Deligne.FRR
