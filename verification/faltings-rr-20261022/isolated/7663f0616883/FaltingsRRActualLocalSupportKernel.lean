import FaltingsPrimeHorizontalOrderedKernelIso

/-! Literal original support kernel on an affine open isolating one of its
already constructed complex points. This is an application of the existing
support split and Mathlib's open-cover kernel theorem, not a new support,
quotient map, or ideal-pullback isomorphism. SOURCE ONLY until centrally checked. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)

attribute [local instance] coordinateAlgebra
local instance localSupportGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E
local instance localSupportGenericFinite : FiniteDimensional K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_finite C E
local instance localSupportGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_separable C E

/-- The kernel is the intersection of the SAME original component kernels. -/
theorem primeHorizontalActualSupport_ideal_iInf
    (W : (complexFibre C σ).affineOpens) :
    letI : Algebra K ℂ := σ.toAlgebra
    (arithmeticComplexSupportInclusion C σ E).ker.ideal W =
      ⨅ j : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
        (primeHorizontalOriginalPoint C E σ j).val.ker.ideal W := by
  letI : Algebra K ℂ := σ.toAlgebra
  let g := (primeHorizontalOriginalSupportSplit C E σ).hom ≫
    (primeHorizontalActualSupportIso C E σ).hom ≫
      arithmeticComplexSupportInclusion C σ E
  have h := Scheme.Hom.iInf_ker_openCover_map_comp_apply g
    (sigmaOpenCover (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) =>
      Spec (CommRingCat.of ℂ))) W
  change (⨅ j : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
    (Sigma.ι (fun _ : primeHorizontalPointIndex K (primeHorizontalGenericField C E) =>
      Spec (CommRingCat.of ℂ)) j ≫ g).ker.ideal W) = g.ker.ideal W at h
  simpa only [g, Category.assoc, primeHorizontalActualSupport_component,
    Scheme.Hom.ker_comp_of_isIso] using h.symm

run_cmd do (← IO.getStderr).putStrLn "LOCAL_SUPPORT_KERNEL: original component intersection"

/-- An excluded original point contributes the top ideal, not a quotient
comparison or a chosen evaluation map. -/
private theorem primeHorizontalOriginalPoint_ideal_top
    (W : (complexFibre C σ).affineOpens) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ j : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      (primeHorizontalOriginalPoint C E σ j).val default ∉ W.1 →
      (primeHorizontalOriginalPoint C E σ j).val.ker.ideal W = ⊤ := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro j hj
  let q := primeHorizontalOriginalPoint C E σ j
  letI : IsClosedImmersion q.val :=
    isClosedImmersion_of_comp_eq_id (complexFibreMap C σ) q.val q.property
  have hEmpty : q.val ⁻¹ᵁ W.1 = ⊥ := by
    ext x
    constructor
    · intro hx
      exact (hj (by simpa only [Subsingleton.elim x default] using hx)).elim
    · intro hx
      exact False.elim hx
  haveI : Subsingleton Γ(Spec (CommRingCat.of ℂ), q.val ⁻¹ᵁ W.1) := by
    rw [hEmpty]
    infer_instance
  change q.val.ker.ideal W = ⊤
  rw [Scheme.Hom.ker_apply]
  apply top_unique
  intro x hx
  exact Subsingleton.elim _ _

/-- On an affine open excluding all other actual support points, the ORIGINAL
support quotient and the SAME selected original point have equal kernel ideals.
The only local hypothesis is the geometric choice of the isolating open. -/
theorem primeHorizontalActualSupport_ideal_eq_point
    (W : (complexFibre C σ).affineOpens) :
    letI : Algebra K ℂ := σ.toAlgebra
    ∀ j : primeHorizontalPointIndex K (primeHorizontalGenericField C E),
      (∀ k, k ≠ j → (primeHorizontalOriginalPoint C E σ k).val default ∉ W.1) →
      (arithmeticComplexSupportInclusion C σ E).ker.ideal W =
        (primeHorizontalOriginalPoint C E σ j).val.ker.ideal W := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro j hAway
  rw [primeHorizontalActualSupport_ideal_iInf C E σ W]
  apply le_antisymm (iInf_le _ j)
  apply le_iInf
  intro k
  by_cases hkj : k = j
  · subst k
    exact le_rfl
  · rw [primeHorizontalOriginalPoint_ideal_top C E σ W k (hAway k hkj)]
    exact le_top

run_cmd do (← IO.getStderr).putStrLn "LOCAL_SUPPORT_KERNEL: original selected-point kernel"
#print axioms primeHorizontalActualSupport_ideal_iInf
#print axioms primeHorizontalOriginalPoint_ideal_top
#print axioms primeHorizontalActualSupport_ideal_eq_point
end ArithCoh.Faltings.RiemannRochConstruction
