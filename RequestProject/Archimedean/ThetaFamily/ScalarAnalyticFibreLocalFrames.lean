import RequestProject.Archimedean.ThetaFamily.TwoFrameFibreSectionSheaf
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Analytic scalar germs for the actual two-frame section receiver

Analytic order is explicitly `ω`. The scalar predicate uses local ambient
representatives on an already given complex charted space. Its algebra rules
supply direct frame-coordinate trivializations of the actual dependent-section
sheaves. The final specialization keeps the original curve atlas and the open
parameter disk, with the displayed slice `x ↦ (x, ⟨q, hq⟩)`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory TopologicalSpace Opposite Set
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections

open TwoFrameFibreSectionSheaf

section ScalarGerms

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℂ E H)

/-- A scalar function has an ambient analytic representative on its open domain. -/
def analyticPrelocal : TopCat.PrelocalPredicate (fun _ : TopCat.of M => ℂ) where
  pred {U} a := ∃ g : M → ℂ,
    ContMDiffOn I (𝓘(ℂ, ℂ)) ω g (U : Set M) ∧ ∀ x : U, g x.val = a x
  res {U V} j a ha := by
    obtain ⟨g, hg, he⟩ := ha
    exact ⟨g, hg.mono j.le, fun x => he ⟨x.val, j.le x.property⟩⟩

/-- Genuine analytic germs in the supplied topology and atlas. -/
def analyticGerms : TopCat.LocalPredicate (fun _ : TopCat.of M => ℂ) :=
  (analyticPrelocal (M := M) I).sheafify

local notation "P" => analyticGerms (M := M) I

theorem analyticGerms_of_contMDiffOn (U : Opens (TopCat.of M)) (g : M → ℂ)
    (hg : ContMDiffOn I (𝓘(ℂ, ℂ)) ω g (U : Set M)) :
    (P).pred (fun x : U => g x.val) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨g, hg, fun _ => rfl⟩

theorem analyticGerms_const (U : Opens (TopCat.of M)) (z : ℂ) :
    (P).pred (fun _ : U => z) :=
  analyticGerms_of_contMDiffOn I U (fun _ => z) contMDiffOn_const

theorem analyticGerms_add {U : Opens (TopCat.of M)} {a b : U → ℂ}
    (ha : (P).pred a) (hb : (P).pred b) : (P).pred (fun x => a x + b x) := by
  intro x
  obtain ⟨Va, hxa, ia, ga, hga, hea⟩ := ha x
  obtain ⟨Vb, hxb, ib, gb, hgb, heb⟩ := hb x
  refine ⟨Va ⊓ Vb, ⟨hxa, hxb⟩, Va.infLELeft Vb ≫ ia,
    ga + gb, (hga.mono inf_le_left).add (hgb.mono inf_le_right), ?_⟩
  intro y
  change ga y.val + gb y.val = _
  exact congrArg₂ (· + ·) (hea ⟨y.val, y.property.1⟩) (heb ⟨y.val, y.property.2⟩)

theorem analyticGerms_smul {U : Opens (TopCat.of M)} (r : ℂ) {a : U → ℂ}
    (ha : (P).pred a) : (P).pred (fun x => r • a x) := by
  intro x
  obtain ⟨V, hx, i, g, hg, he⟩ := ha x
  refine ⟨V, hx, i, fun y => r • g y, contMDiffOn_const.smul hg, ?_⟩
  intro y
  exact congrArg (fun z : ℂ => r • z) (he y)

theorem analyticGerms_mul {U : Opens (TopCat.of M)} {a b : U → ℂ}
    (ha : (P).pred a) (hb : (P).pred b) : (P).pred (fun x => a x * b x) := by
  intro x
  obtain ⟨Va, hxa, ia, ga, hga, hea⟩ := ha x
  obtain ⟨Vb, hxb, ib, gb, hgb, heb⟩ := hb x
  refine ⟨Va ⊓ Vb, ⟨hxa, hxb⟩, Va.infLELeft Vb ≫ ia,
    ga * gb, (hga.mono inf_le_left).mul (hgb.mono inf_le_right), ?_⟩
  intro y
  change ga y.val * gb y.val = _
  exact congrArg₂ (· * ·) (hea ⟨y.val, y.property.1⟩) (heb ⟨y.val, y.property.2⟩)

theorem analyticGerms_inv {U : Opens (TopCat.of M)} {a : U → ℂ}
    (ha : (P).pred a) (hzero : ∀ x : U, a x ≠ 0) :
    (P).pred (fun x => (a x)⁻¹) := by
  intro x
  obtain ⟨V, hx, i, g, hg, he⟩ := ha x
  refine ⟨V, hx, i, fun y => (g y)⁻¹, hg.inv₀ ?_, ?_⟩
  · intro y hy
    rw [he ⟨y, hy⟩]
    exact hzero ⟨y, i.le hy⟩
  · intro y
    exact congrArg (fun z : ℂ => z⁻¹) (he y)

/-- The complex-linear part of the scalar analytic structure. -/
def analyticGerms_linear : ScalarLinear P where
  zero U := analyticGerms_const I U 0
  add U a b ha hb := analyticGerms_add I ha hb
  smul U r a ha := analyticGerms_smul I r ha

/-- Analytic scalar functions on a fixed open form a complex submodule. -/
def scalarSectionSubmodule (U : Opens (TopCat.of M)) : Submodule ℂ (U → ℂ) where
  carrier := {a | (P).pred a}
  zero_mem' := by simpa only [Pi.zero_apply] using analyticGerms_const I U 0
  add_mem' := by
    intro a b ha hb
    simpa only [Pi.add_apply] using analyticGerms_add I ha hb
  smul_mem' := by
    intro r a ha
    simpa only [Pi.smul_apply] using analyticGerms_smul I r ha

section Pullback

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
  (J : ModelWithCorners ℂ E' H') (j : N → M) (hj : ContMDiff J I ω j)

/-- Analytic composition discharges the receiver's scalar pullback premise. -/
theorem analyticGerms_pullback :
    ScalarPullbackPreserves (B := TopCat.of M) (Y := TopCat.of N) j hj.continuous
      P (analyticGerms (M := N) J) := by
  intro U a ha y
  obtain ⟨V, hy, i, g, hg, he⟩ := ha ⟨j y.val, y.property⟩
  let W : Opens (TopCat.of N) := preimageOpen j hj.continuous V
  refine ⟨W, hy, homOfLE (fun z hz => i.le hz), g ∘ j,
    hg.comp hj.contMDiffOn (fun _ hz => hz), ?_⟩
  intro z
  exact he ⟨j z.val, z.property⟩

end Pullback

section LocalFrames

variable (T : TopCat.of M → ModuleCat.{0} ℂ) (U : Bool → Opens (TopCat.of M))
  (c : ∀ i (x : U i), T x.val ≃ₗ[ℂ] ℂ)
  (g : (U false ⊓ U true : Opens (TopCat.of M)) → ℂ)
  (hchange : ∀ (x : (U false ⊓ U true : Opens (TopCat.of M))) (v : T x.val),
    c false ⟨x.val, x.property.1⟩ v = g x * c true ⟨x.val, x.property.2⟩ v)

variable (hg : (analyticGerms (M := M) I).pred (U := U false ⊓ U true) g)
variable (hzero : ∀ x, g x ≠ 0)

include g hchange hg hzero in
/-- On a frame open, analyticity in one coordinate is equivalent to the
independently imposed two-frame coefficient predicate. Inversion is used only
on the actual nowhere-zero overlap transition. -/
theorem coefficientPredicate_iff_frame (i : Bool) (V : Opens (TopCat.of M))
    (hV : V ≤ U i) (s : ∀ x : V, T x.val) :
    (coefficientPredicate T U c P).pred s ↔
      (P).pred (fun x : V => c i ⟨x.val, hV x.property⟩ (s x)) := by
  constructor
  · intro hs
    exact (P).res (homOfLE (le_inf le_rfl hV)) _ (hs i)
  · intro hs k
    cases i <;> cases k
    · exact (P).res (V.infLELeft (U false)) _ hs
    · have hW : V ⊓ U true ≤ U false ⊓ U true :=
        fun _ hx => ⟨hV hx.1, hx.2⟩
      have hgW := (P).res (homOfLE hW) g hg
      have hiW := analyticGerms_inv I hgW
        (fun x => hzero ⟨x.val, hW x.property⟩)
      have hsW := (P).res (V.infLELeft (U true)) _ hs
      have hm := analyticGerms_mul I hiW hsW
      convert hm using 1
      funext x
      change c true ⟨x.val, x.property.2⟩ (s ⟨x.val, x.property.1⟩) =
        (g ⟨x.val, hV x.property.1, x.property.2⟩)⁻¹ *
          c false ⟨x.val, hV x.property.1⟩ (s ⟨x.val, x.property.1⟩)
      rw [hchange ⟨x.val, hV x.property.1, x.property.2⟩]
      simp only [← mul_assoc, inv_mul_cancel₀ (hzero _), one_mul]
    · have hW : V ⊓ U false ≤ U false ⊓ U true :=
        fun _ hx => ⟨hx.2, hV hx.1⟩
      have hgW := (P).res (homOfLE hW) g hg
      have hsW := (P).res (V.infLELeft (U false)) _ hs
      have hm := analyticGerms_mul I hgW hsW
      convert hm using 1
      funext x
      exact hchange ⟨x.val, x.property.2, hV x.property.1⟩ _
    · exact (P).res (V.infLELeft (U true)) _ hs

/-- The local coefficient trivialization uses the actual fibre coordinates
and their actual inverses on every subopen of a frame domain. -/
def frameSectionEquiv (i : Bool) (V : Opens (TopCat.of M)) (hV : V ≤ U i) :
    Sections T U c P V ≃ {a : V → ℂ // (P).pred a} where
  toFun s := ⟨fun x => c i ⟨x.val, hV x.property⟩ (s.val x),
    (coefficientPredicate_iff_frame I T U c g hchange hg hzero i V hV s.val).mp s.property⟩
  invFun a := ⟨fun x => (c i ⟨x.val, hV x.property⟩).symm (a.val x),
    (coefficientPredicate_iff_frame I T U c g hchange hg hzero i V hV _).mpr
      (by simpa only [LinearEquiv.apply_symm_apply] using a.property)⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    exact (c i ⟨x.val, hV x.property⟩).symm_apply_apply _
  right_inv a := by
    apply Subtype.ext
    funext x
    exact (c i ⟨x.val, hV x.property⟩).apply_symm_apply _

/-- The displayed local trivializations are complex linear. -/
def frameSectionLinearEquiv (i : Bool) (V : Opens (TopCat.of M)) (hV : V ≤ U i) :
    sectionSubmodule T U c P (analyticGerms_linear I) V ≃ₗ[ℂ]
      scalarSectionSubmodule I V where
  toEquiv := frameSectionEquiv I T U c g hchange hg hzero i V hV
  map_add' s t := by
    apply Subtype.ext
    funext x
    exact (c i ⟨x.val, hV x.property⟩).map_add _ _
  map_smul' r s := by
    apply Subtype.ext
    funext x
    exact (c i ⟨x.val, hV x.property⟩).map_smul _ _

/-- The local coefficient maps commute with restriction on the actual sections. -/
theorem frameSectionEquiv_restrict (i : Bool) (V W : Opens (TopCat.of M))
    (hV : V ≤ U i) (hWV : W ≤ V) (s : Sections T U c P V) :
    (frameSectionEquiv I T U c g hchange hg hzero i W (hWV.trans hV)
      ⟨fun x => s.val ⟨x.val, hWV x.property⟩,
        (coefficientPredicate T U c P).res (homOfLE hWV) s.val s.property⟩).val =
      fun x : W => (frameSectionEquiv I T U c g hchange hg hzero i V hV s).val
        ⟨x.val, hWV x.property⟩ := rfl

/-- Multiplication by an analytic scalar function preserves the actual section
space. Together with the coordinate identity below, this is the needed local
rank-one scalar compatibility, without a separate ringed-sheaf framework. -/
def scalarMultiplySection (V : Opens (TopCat.of M))
    (a : scalarSectionSubmodule I V)
    (s : sectionSubmodule T U c P (analyticGerms_linear I) V) :
    sectionSubmodule T U c P (analyticGerms_linear I) V :=
  ⟨fun x => a.val x • s.val x, by
    intro i
    have ha := (P).res (V.infLELeft (U i)) a.val a.property
    have hm := analyticGerms_mul I ha (s.property i)
    simpa only [map_smul, smul_eq_mul] using hm⟩

/-- The trivialization intertwines multiplication by every analytic scalar. -/
theorem frameSectionLinearEquiv_scalarMultiply (i : Bool) (V : Opens (TopCat.of M))
    (hV : V ≤ U i) (a : scalarSectionSubmodule I V)
    (s : sectionSubmodule T U c P (analyticGerms_linear I) V) (x : V) :
    (frameSectionLinearEquiv I T U c g hchange hg hzero i V hV
      (scalarMultiplySection I T U c V a s)).val x =
      a.val x * (frameSectionLinearEquiv I T U c g hchange hg hzero i V hV s).val x := by
  simpa only [smul_eq_mul] using
    (c i ⟨x.val, hV x.property⟩).map_smul (a.val x) (s.val x)

end LocalFrames

/-- The actual family side of the two-frame receiver has direct local
analytic coefficient trivializations once its displayed transition is analytic. -/
def familyFrameSectionLinearEquiv {F G : TopCat.of M → ModuleCat.{0} ℂ}
    (d : Data F G) (hg : (P).pred d.transition)
    (i : Bool) (V : Opens (TopCat.of M)) (hV : V ≤ d.opens i) :
    sectionSubmodule F d.opens d.familyCoord P (analyticGerms_linear I) V ≃ₗ[ℂ]
      scalarSectionSubmodule I V :=
  frameSectionLinearEquiv I F d.opens d.familyCoord d.transition
    d.family_change hg (transition_ne_zero d) i V hV

/-- The original fibre side has its own local analytic trivializations. -/
def originalFrameSectionLinearEquiv {F G : TopCat.of M → ModuleCat.{0} ℂ}
    (d : Data F G) (hg : (P).pred d.transition)
    (i : Bool) (V : Opens (TopCat.of M)) (hV : V ≤ d.opens i) :
    sectionSubmodule G d.opens d.originalCoord P (analyticGerms_linear I) V ≃ₗ[ℂ]
      scalarSectionSubmodule I V :=
  frameSectionLinearEquiv I G d.opens d.originalCoord d.transition
    d.original_change hg (transition_ne_zero d) i V hV

end ScalarGerms

/-- The parameter disk as an actual open subspace of the original complex line. -/
def parameterDisk (r : ℝ) : Opens ℂ :=
  ⟨{q | ‖q‖ < r / 4}, isOpen_lt continuous_norm continuous_const⟩

end ArithCoh.Archimedean.ThetaFamily.ScalarAnalyticFibreSections
