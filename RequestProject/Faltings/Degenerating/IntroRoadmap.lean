module

public import RequestProject.Faltings.Degenerating.IntroRoadmap_Defs
public import Mathlib.Tactic

/-!
# Introduction roadmap — formal consequences (§1)

`AsymptoticEq` is an equivalence relation; the naive hope is the special
case of the homogeneous-degree-one shape with `R` a linear form and no
log-log term (so the paper's answer is a genuine generalization, and
refuting the naive hope = the true `R` is nonlinear); the §1 arc packaged
as one roadmap theorem over the named claims.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degenerating.IntroRoadmap

public theorem asymptoticEq_refl {S : Type} (f : S → ℝ) :
    AsymptoticEq f f :=
  ⟨0, fun s => by simp⟩

public theorem asymptoticEq_symm {S : Type} {f g : S → ℝ}
    (h : AsymptoticEq f g) : AsymptoticEq g f := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, fun s => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (hC s)
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -C ≤ -(f s - g s) := neg_le_neg hu
    rwa [show -(f s - g s) = g s - f s from by ring] at h1
  · have h2 : -(f s - g s) ≤ C := by
      have h3 := neg_le_neg hl
      rwa [neg_neg] at h3
    rwa [show -(f s - g s) = g s - f s from by ring] at h2

public theorem asymptoticEq_trans {S : Type} {f g h : S → ℝ}
    (h1 : AsymptoticEq f g) (h2 : AsymptoticEq g h) :
    AsymptoticEq f h := by
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨C₁ + C₂, fun s => ?_⟩
  have e : f s - h s = (f s - g s) + (g s - h s) := by ring
  obtain ⟨h1l, h1u⟩ := abs_le.mp (hC₁ s)
  obtain ⟨h2l, h2u⟩ := abs_le.mp (hC₂ s)
  rw [e, abs_le]
  refine ⟨?_, ?_⟩
  · calc -(C₁ + C₂) = -C₁ + -C₂ := by ring
      _ ≤ (f s - g s) + (g s - h s) := add_le_add h1l h2l
  · exact add_le_add h1u h2u

/-- The naive hope is the linear-form special case of the
homogeneous-degree-one shape (with zero log-log correction). -/
public theorem naiveHope_homogDeg1 (setup : DegenSetup)
    (h : NaiveHope setup) :
    ∃ R : HomogDeg1RatFun setup.nE, ∃ C : ℝ, ∀ s : setup.S,
      |setup.delta s - R.toFun (setup.logt s)| ≤ C := by
  obtain ⟨q, C, hC⟩ := h
  refine ⟨⟨fun u => ∑ e, (q e : ℝ) * u e, ?_⟩, C, ?_⟩
  · intro c _ u
    show (∑ e, (q e : ℝ) * (c * u e)) = c * ∑ e, (q e : ℝ) * u e
    have h : ∀ e : Fin setup.nE,
        (q e : ℝ) * (c * u e) = c * ((q e : ℝ) * u e) := fun e => by ring
    calc (∑ e, (q e : ℝ) * (c * u e))
        = ∑ e, c * ((q e : ℝ) * u e) :=
          Finset.sum_congr rfl (fun e _ => h e)
      _ = c * ∑ e, (q e : ℝ) * u e := (Finset.mul_sum _ _ _).symm
  · intro s
    show |setup.delta s - ∑ e, (q e : ℝ) * setup.logt s e| ≤ C
    exact hC s

/-- The §1 arc: from the paper's named claims, `δ` follows the
homogeneous-degree-one rational shape, the naive hope is refuted, and the
Green's-function / method / metric pictures hold. -/
public theorem intro_roadmap_summary (setup : DegenSetup)
    (P : PaperIntroClaims setup) :
    (∃ R : HomogDeg1RatFun setup.nE, ActualBehavior setup R) ∧
      ¬ NaiveHope setup ∧
      GreenVertexShape P.greenData ∧
      GreenAnnulusShape P.annulusData ∧
      LinearModelShape P.arFuns ∧
      ReferenceMetricShape P.metricDiff :=
  ⟨P.main_result, P.naive_refuted, P.green_vertex, P.green_annulus,
    P.linear_model, P.reference_metric⟩

end ArithCoh.Faltings.Degenerating.IntroRoadmap
