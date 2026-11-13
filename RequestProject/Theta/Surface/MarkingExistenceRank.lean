module

public import RequestProject.Theta.Surface.MarkingExistenceLattice
public import RequestProject.Theta.Surface.DolbeaultXSigma
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# T6 / L1: the rank of the loop-period group from finite generation and de Rham surjectivity

The route avoids π₁ and discreteness arguments. Two topological inputs, as Props:

* `LoopPeriodsFG S`: the loop-period group `Λ` is finitely generated (step 1 of the nerve route);
* `LoopCharactersRealizable S`: every additive character `χ : Λ → ℝ` is the period map of a closed
  `C^∞` real form (step 2, Čech–de Rham on a finite convex cover).

Then (step 3, proved here) `loopLatticeRank_of_fg_of_characters`: with the Hodge input,
`Λ` is free of rank exactly `2 · genus S`, i.e. `LoopLatticeRank S`. The real-period map
`T f = (Re eₖ(f))ₖ` for a ℤ-basis `e` of `Λ` is injective (`eq_zero_of_re_loopPeriods`) and
surjective (characters are periods of closed forms, hence by Hodge of some `Re (f dz)`), so
`rank Λ = dim_ℝ holForms = 2g`. On `X_σ` the Hodge input is `hodgeDecompositionExistsSmooth_xSigma`
(`loopLatticeRank_xSigma_of_fg_of_characters`).
-/

@[expose] public noncomputable section

open Set Complex
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

variable (S) in
/-- **Step 1**: the loop-period group is finitely generated. -/
def LoopPeriodsFG : Prop := (loopPeriods S).FG

variable (S) in
/-- **Step 2**: every real character of the loop-period group is realised by the periods of a
closed `C^∞` real form. -/
def LoopCharactersRealizable : Prop :=
  ∀ χ : loopPeriods S →+ ℝ, ∃ α : SmoothRealForm S, α.IsClosedForm ∧
    ∀ γ : ChartLoop S, α.chainPeriod γ.chain = χ ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩

/-- Loop periods of a closed form are those of `Re f`, under the Hodge input. -/
theorem exists_holForm_of_closed (hH : HodgeDecompositionExistsSmooth S) (α : SmoothRealForm S)
    (hα : α.IsClosedForm) : ∃ f : holForms S, ∀ γ : ChartLoop S,
      α.chainPeriod γ.chain = (chainIntegral S γ f).re := by
  obtain ⟨f, φ, hφ⟩ := hH α hα
  exact ⟨f, fun γ => sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero α.coeff
    (fun i => (α.smooth i).continuousOn) f φ hφ γ)⟩

instance loopPeriods_isTorsionFree : Module.IsTorsionFree ℤ (loopPeriods S) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun n l h => ?_
  by_cases hn : n = 0
  · exact Or.inl hn
  refine Or.inr (Subtype.ext (LinearMap.ext fun f => ?_))
  have h1 := congrArg (fun x : loopPeriods S => (x : holForms S →ₗ[ℂ] ℂ) f) h
  simp only [AddSubgroup.coe_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    ZeroMemClass.coe_zero, LinearMap.zero_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn)

variable [CompactSpace M] [T2Space M] [PreconnectedSpace M] [Nonempty M]

/-- **Step 3**: finite generation, realisable characters and the Hodge input give L1. -/
theorem loopLatticeRank_of_fg_of_characters (hFG : LoopPeriodsFG S)
    (hχ : LoopCharactersRealizable S) (hH : HodgeDecompositionExistsSmooth S) :
    LoopLatticeRank S := by
  haveI := holForms_finiteDimensional (S := S)
  haveI : FiniteDimensional ℝ (holForms S) := Module.Finite.trans ℂ (holForms S)
  haveI : Module.Finite ℤ (loopPeriods S) :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_addSubgroup_fg _).2 hFG)
  set r := Module.finrank ℤ (loopPeriods S)
  let e := Module.finBasis ℤ (loopPeriods S)
  let T : holForms S →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun k => Complex.reLm ∘ₗ ((e k : holForms S →ₗ[ℂ] ℂ).restrictScalars ℝ)
  have hT : ∀ f k, T f k = ((e k : holForms S →ₗ[ℂ] ℂ) f).re := fun _ _ => rfl
  -- every element of Λ is a ℤ-combination of the basis
  have hcomb : ∀ (l : loopPeriods S) (f : holForms S),
      ((l : holForms S →ₗ[ℂ] ℂ) f).re = ∑ k, (e.repr l k : ℝ) * T f k := by
    intro l f
    conv_lhs => rw [← e.sum_repr l]
    rw [AddSubgroup.val_finset_sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply, Complex.re_sum, hT]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [AddSubgroup.coe_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Complex.mul_re]
    simp
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine eq_zero_of_re_loopPeriods f fun γ => ?_
    have := hcomb ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩ f
    rw [this]
    simp [hf]
  have hsurj : Function.Surjective T := by
    intro a
    let χ : loopPeriods S →+ ℝ := (e.constr ℤ (fun k => a k)).toAddMonoidHom
    obtain ⟨α, hα, hper⟩ := hχ χ
    obtain ⟨f, hf⟩ := exists_holForm_of_closed hH α hα
    refine ⟨f, funext fun k => ?_⟩
    obtain ⟨γ, hγ⟩ := (mem_loopPeriods_iff (S := S)).1 (e k).2
    have h1 := hper γ
    rw [hf γ] at h1
    have hek : (⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩ : loopPeriods S) = e k :=
      Subtype.ext hγ
    rw [hek] at h1
    change ((e k : holForms S →ₗ[ℂ] ℂ) f).re = a k
    rw [← hγ, h1]
    simp [χ]
  have hdim : Module.finrank ℝ (holForms S) = 2 * genus S := by
    rw [finrank_real_of_complex, genus]
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  have h2 := LinearMap.finrank_range_le T
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  exact ⟨Module.finBasisOfFinrankEq ℤ (loopPeriods S) (by omega)⟩

section XSigma

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
    (ArithCoh.Archimedean.genericFibreMap C)}
  {P : ArithCoh.Archimedean.ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}

local instance rankXSigmaTopology :
    TopologicalSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
  ArithCoh.Archimedean.complexRationalPointTopology C σ

/-- **L1 on `X_σ`** from steps 1 and 2 (the Hodge input is built there). -/
theorem loopLatticeRank_xSigma_of_fg_of_characters
    [Nonempty (ArithCoh.Archimedean.ComplexRationalPoint C σ)]
    (hConnected : PreconnectedSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ))
    (hFG : LoopPeriodsFG (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P))
    (hχ : LoopCharactersRealizable
      (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P)) :
    LoopLatticeRank (ArithCoh.Archimedean.complexFibrePartitionHolAtlas C σ hSmooth P) := by
  haveI := ArithCoh.Archimedean.complexRationalPoint_compactSpace C σ
  haveI := ArithCoh.Archimedean.complexRationalPoint_t2Space C σ
  exact loopLatticeRank_of_fg_of_characters hFG hχ (hodgeDecompositionExistsSmooth_xSigma hConnected)

end XSigma

end ArithCoh.Theta
