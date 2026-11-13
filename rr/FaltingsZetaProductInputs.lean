import FaltingsZetaProductInequality
import FaltingsRRPublicNamesUnfold
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.Archimedean.AlgebraicFibres

/-! # Row Z15 `hmul`: discharged inputs of `frrZ_hmul_of_rationalPlace`

* (vi) `frrZ_hfin`: `K ⊗_{O_K} H⁰(X, O(D))` is finite-dimensional over `K`, for every finite `D`
  (`O(D)` locally of rank one, `arithmeticCurve_Hq_finite`, then base change).
  `frrZ_hmul_of_rationalPlace_fin` is `frrZ_hmul_of_rationalPlace` with `hfin` discharged.
* (iv-a) `genericFibre_exists_closedPoint_finite`: the generic fibre `X_K` has a closed point `x` with
  `Spec κ(x) → Spec K` finite, i.e. `κ(x)` finite over `K` (Zariski / Nullstellensatz via Mathlib's
  `isFinite_iff_locallyOfFiniteType_of_jacobsonSpace`). Nonemptiness of `X_K` from `hGI`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open scoped TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `H⁰(X, O(D))` is a finitely generated `O_K`-module. -/
theorem frrZ_H0Lattice_finite (d : RR.Prime C →₀ ℤ) :
    Module.Finite (𝓞 K) (FaltingsZetaH0Lattice C hregular hdim d) :=
  ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C _
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
      (RR.divisorSheaf_locallyRankOne C hregular hdim
        (includeFinite (RR.Prime C) (InfinitePlace K) d))) 0

/-- **(vi) `hfin`**: `K ⊗_{O_K} H⁰(X, O(D))` is finite-dimensional over `K`. -/
theorem frrZ_hfin (d : RR.Prime C →₀ ℤ) :
    Module.Finite K (K ⊗[𝓞 K] FaltingsZetaH0Lattice C hregular hdim d) := by
  haveI := frrZ_H0Lattice_finite C hregular hdim d
  infer_instance

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- `frrZ_hmul_of_rationalPlace` with `hfin` discharged; the remaining inputs are (iv)/(v). -/
theorem frrZ_hmul_of_rationalPlace_fin (κ : RR.Prime C →₀ ℤ)
    {K' F' : Type} [Field K'] [Field F'] [Algebra K K'] [Algebra K' F'] [Algebra C.X.functionField F']
    [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K C.X.functionField F']
    (hdisj : Function.Injective
      ((IsScalarTower.toAlgHom K C.X.functionField F').toLinearMap.liftBaseChange K'))
    (v : AddValuation F' (WithTop ℤ)) (hK : ∀ c : K', c ≠ 0 → v (algebraMap K' F' c) = 0)
    (hres : ∀ f g : F', f ≠ 0 → g ≠ 0 → v f = v g → ∃ c : K', v f < v (f - c • g)) :
    ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1 :=
  frrZ_hmul_of_rationalPlace C hregular hdim κ hdisj v hK hres (frrZ_hfin C hregular hdim)

omit [IsIntegral C.X] in
/-- `X_K → Spec K` is locally of finite type (base change of the proper `C.f`). -/
theorem genericFibreMap_locallyOfFiniteType : LocallyOfFiniteType (genericFibreMap C) := by
  haveI := C.proper
  unfold genericFibreMap
  infer_instance

omit [IsIntegral C.X] in
/-- **(iv-a)**: `X_K` has a closed point `x` whose residue field is finite over `K`:
`Spec κ(x) → X_K → Spec K` is a finite morphism, `Spec.map φ` for a finite `φ : K → κ(x)`. -/
theorem genericFibre_exists_closedPoint_finite (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    ∃ x : genericFibre C, IsClosed ({x} : Set (genericFibre C)) ∧
      ∃ φ : CommRingCat.of K ⟶ (genericFibre C).residueField x,
        Spec.map φ = (genericFibre C).fromSpecResidueField x ≫ genericFibreMap C ∧ φ.hom.Finite := by
  haveI := genericFibreMap_locallyOfFiniteType C
  haveI : JacobsonSpace (genericFibre C) := LocallyOfFiniteType.jacobsonSpace (genericFibreMap C)
  haveI : IrreducibleSpace (genericFibre C) :=
    hGI.geometrically_irreducibleSpace (𝟙 _) (𝟙 _) (genericFibreMap C) (IsPullback.id_horiz _)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := genericFibre C) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  refine ⟨x, hx, ?_⟩
  haveI hlft : LocallyOfFiniteType ((genericFibre C).fromSpecResidueField x) :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hx
  have hfin : IsFinite ((genericFibre C).fromSpecResidueField x ≫ genericFibreMap C) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective ((genericFibre C).fromSpecResidueField x ≫ genericFibreMap C)
  refine ⟨φ, hφ, ?_⟩
  rw [← IsFinite.SpecMap_iff, hφ]
  exact hfin

end ArithCoh.Faltings.Zeta

#print axioms ArithCoh.Faltings.Zeta.frrZ_H0Lattice_finite
#print axioms ArithCoh.Faltings.Zeta.frrZ_hfin
#print axioms ArithCoh.Faltings.Zeta.frrZ_hmul_of_rationalPlace_fin
#print axioms ArithCoh.Faltings.Zeta.genericFibreMap_locallyOfFiniteType
#print axioms ArithCoh.Faltings.Zeta.genericFibre_exists_closedPoint_finite
#print axioms ArithCoh.Faltings.Zeta.frrZ_mem_generic_iff
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaH0_eq_finrank_generic
#print axioms ArithCoh.Faltings.Zeta.frrZ_hmul_of_rationalPlace
