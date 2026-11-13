import FaltingsRRActualSuffixInsertionApplication

/-! SOURCE ONLY / UNCOMPILED. The empty-list application of the SAME original
sequence insertion. The quotient is the actual cokernel of the identity.
All exterior generators below are degree-zero generators, not chosen scalars. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

private def originalEmptyBasis (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] : Module.Basis (Fin 0) ℂ V :=
  Module.Basis.ofEquivFun (LinearEquiv.ofSubsingleton V (Fin 0 → ℂ))

/-- The right-empty exact row uses its original identity injection. -/
private theorem originalRowExterior_right_empty
    {V Z : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (P : ExactRow ℂ V V Z) (hi : P.i = LinearMap.id)
    (b : Module.Basis (Fin 0) ℂ Z) (v : TopExterior V) :
    rowExterior P (v ⊗ₜ[ℂ] topDetVector b) = v := by
  let a := Module.finBasis ℂ V
  have hb : (orderedSumBasis a b).map (P.split P.chooseSection) = a := by
    apply Module.Basis.eq_of_apply_eq
    intro j
    exact (rowAdaptedBasis_left a b P P.chooseSection j).trans
      (by rw [hi, LinearMap.id_apply]; rfl)
  obtain ⟨c, rfl⟩ := topDetVector_spans a v
  rw [← TensorProduct.smul_tmul', map_smul,
    rowExterior_topDetVector P a b P.chooseSection, hb]

/-- The left-empty exact row uses its original identity projection. -/
private theorem originalRowExterior_left_empty
    {V Z : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    (P : ExactRow ℂ Z V V) (hq : P.q = LinearMap.id)
    (a : Module.Basis (Fin 0) ℂ Z) (v : TopExterior V) :
    rowExterior P (topDetVector a ⊗ₜ[ℂ] v) = v := by
  let b := Module.finBasis ℂ V
  let ab := (orderedSumBasis a b).map (P.split P.chooseSection)
  have hs (x : V) : P.chooseSection.1 x = x := by
    have h := LinearMap.congr_fun P.chooseSection.2 x
    simpa only [LinearMap.comp_apply, hq, LinearMap.id_apply] using h
  have hb : ab.reindex (finCongr (Nat.zero_add _)) = b := by
    apply Module.Basis.eq_of_apply_eq
    intro j
    rw [Module.Basis.reindex_apply]
    have hj : (finCongr (Nat.zero_add _)).symm j = Fin.natAdd 0 j := by
      apply Fin.ext
      simp
    rw [hj]
    exact (rowAdaptedBasis_right a b P P.chooseSection j).trans (hs (b j))
  obtain ⟨c, rfl⟩ := topDetVector_spans b v
  rw [TensorProduct.tmul_smul, map_smul,
    rowExterior_topDetVector P a b P.chooseSection,
    ← topDetVector_reindex_finCongr ab (Nat.zero_add _), hb]

/-- The middle row on three zero modules carries their canonical empty
exterior generators to the canonical empty exterior generator. -/
private theorem originalRowExterior_empty
    {U Q V : Type*}
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : ExactRow ℂ U Q V)
    (a : Module.Basis (Fin 0) ℂ U) (b : Module.Basis (Fin 0) ℂ Q)
    (c : Module.Basis (Fin 0) ℂ V) :
    rowExterior P (topDetVector a ⊗ₜ[ℂ] topDetVector c) = topDetVector b := by
  rw [rowExterior_topDetVector P a c P.chooseSection]
  congr 1
  apply Module.Basis.eq_of_apply_eq
  intro j
  exact Fin.elim0 j

/-- Exact empty-quotient specialization of the existing five-term map.
This retains the original q and δ and proves their image modules are zero. -/
private theorem originalImageInsertion_empty
    {A B Q : Type*}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q] [Subsingleton Q]
    (f : A →ₗ[ℂ] A) (q : A →ₗ[ℂ] Q)
    (δ : Q →ₗ[ℂ] B) (h : B →ₗ[ℂ] B)
    (hf : Function.Injective f) (h₀ : Function.Exact f q)
    (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h)
    (hh : Function.Surjective h)
    (hf_id : f = LinearMap.id) (hh_id : h = LinearMap.id)
    (bQ : Module.Basis (Fin 0) ℂ Q) (z : CohomologyLine A B) :
    imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
      (z ⊗ₜ[ℂ] topDetVector bQ) = z := by
  letI : Subsingleton (LinearMap.range q) := inferInstance
  have hδ (x : Q) : δ x = 0 := by
    rw [Subsingleton.elim x 0, map_zero]
  letI : Subsingleton (LinearMap.range δ) := ⟨by
    intro x y
    apply Subtype.ext
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    exact ha.symm.trans ((hδ a).trans ((hδ b).symm.trans hb))⟩
  let bU := originalEmptyBasis (LinearMap.range q)
  let bV := originalEmptyBasis (LinearMap.range δ)
  have hmid := originalRowExterior_empty (middleImageRow q δ hQ) bU bQ bV
  have hfirst (x : TopExterior A) :=
    originalRowExterior_right_empty (firstImageRow f q hf h₀) hf_id bU x
  have hlast (x : TopExterior B) :=
    originalRowExterior_left_empty (lastImageRow δ h h₁ hh) hh_id bV x
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul a ψ =>
    have hdual :
        ψ.comp ((rowExterior (lastImageRow δ h h₁ hh)).toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior (LinearMap.range δ)) (TopExterior B)
            (topDetVector bV))) = ψ := by
      apply LinearMap.ext
      intro x
      exact congrArg ψ (hlast x)
    unfold imageFiveTermInsertion
    rw [← hmid, fiveTermExteriorMap_tmul, hfirst, hdual]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives
local notation "f" => complexFibreMap C σ
local notation "φ" => baseHom f
variable (N : (complexFibre C σ).Modules)

/-- All cohomology of this actual empty suffix quotient is zero, by the
identity of its original module sheaf being the zero morphism. -/
theorem actualRRSuffixEmpty_cohomology_subsingleton (q : ℕ) :
    Subsingleton (HR φ (cokernel (iteratedInclusion f N [])) q) := by
  change Subsingleton (HR φ (cokernel (𝟙 N)) q)
  have hz := isZero_cokernel_of_epi (𝟙 N)
  have hzero (x : HR φ (cokernel (𝟙 N)) q) : x = 0 := by
    have h := congrArg (fun g => cohomologyLinearMap φ g q x)
      (hz.eq_of_src (𝟙 (cokernel (𝟙 N))) 0)
    simpa only [cohomologyLinearMap_apply, CategoryTheory.Functor.map_id,
      Functor.map_zero, H'map_id, H'map_zero] using h
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- The unique Fin 0 basis of the literal cokernel of the empty inclusion. -/
def actualRRSuffixEmptyH0Basis :
    Module.Basis (Fin 0) ℂ (HR φ (cokernel (iteratedInclusion f N [])) 0) := by
  letI := actualRRSuffixEmpty_cohomology_subsingleton C σ N 0
  exact originalEmptyBasis _

/-- The empty-list total insertion is the identity on the original λ line,
with its actual quotient's canonical degree-zero exterior generator. -/
theorem actualRRSuffixInsertion_empty
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hN : LocallyRankOne N) (z : pointLambda C σ N) :
    actualRRSuffixInsertion C σ hSmooth N hN []
      (z ⊗ₜ[ℂ] topDetVector (actualRRSuffixEmptyH0Basis C σ N)) = z := by
  let S := ShortComplex.cokernelSequence (iteratedInclusion f N [])
  let hS := OriginalCokernel.cokernelSequence_shortExact (iteratedInclusion f N [])
  letI : FiniteDimensional ℂ (HR φ N 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ N 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S.X₁ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S.X₁ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI : FiniteDimensional ℂ (HR φ S.X₂ 0) :=
    complexFibre_line_cohomology_finite C σ N hN 0
  letI : FiniteDimensional ℂ (HR φ S.X₂ 1) :=
    complexFibre_line_cohomology_finite C σ N hN 1
  letI := actualRRSuffixEmpty_cohomology_subsingleton C σ N 0
  letI := actualRRSuffixEmpty_cohomology_subsingleton C σ N 1
  letI : Subsingleton (HR φ S.X₃ 0) :=
    actualRRSuffixEmpty_cohomology_subsingleton C σ N 0
  letI : Subsingleton (HR φ S.X₃ 1) :=
    actualRRSuffixEmpty_cohomology_subsingleton C σ N 1
  letI : FiniteDimensional ℂ (HR φ S.X₃ 0) :=
    (actualRRSuffixEmptyH0Basis C σ N).finiteDimensional_of_finite
  have hf (j : ℕ) : PointPair.seqF φ S j = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change H'map ((moduleSheafToAb (complexFibre C σ)).map (𝟙 N)) j ⊤ x = x
    rw [CategoryTheory.Functor.map_id, H'map_id]
  have key := originalImageInsertion_empty
    (PointPair.seqF φ S 0) (PointPair.seqG φ S 0)
    (PointPair.seqδ φ S hS) (PointPair.seqF φ S 1)
    (PointPair.seqF_zero_injective φ S hS) (PointPair.seqFG_exact φ S hS 0)
    (PointPair.seqGδ_exact φ S hS) (PointPair.seqδF_exact φ S hS)
    (PointPair.seqF_one_surjective φ S hS) (hf 0) (hf 1)
    (actualRRSuffixEmptyH0Basis C σ N) z
  -- `key` has the goal's type only up to unfolding `actualRRSuffixInsertion`
  -- (to `sequenceImageInsertion`/`imageFiveTermInsertion`) and the
  -- `cokernelSequence` projections; the elaborator's unifier times out on this
  -- comparison, so the goal is closed directly and the kernel checks the
  -- definitional equality (fast) when the declaration is added.
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    g.withContext do
      let hd ← Lean.Meta.getLocalDeclFromUserName `key
      g.assign hd.toExpr

end ArithCoh.Faltings.RiemannRochConstruction
