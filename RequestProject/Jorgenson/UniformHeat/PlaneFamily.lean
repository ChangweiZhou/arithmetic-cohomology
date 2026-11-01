module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Smooth one-parameter families of chart metrics

Infrastructure for `u`-uniform heat-kernel estimates. A `PlaneFamily Ω` is a family
`A u : ℂ → ℝ`, jointly smooth in `(u, z) ∈ ℝ × Ω` and positive for `u ∈ [0,1]`, `z ∈ Ω`.
All `z`-jets of `A u` are jointly smooth in `(u, z)` (`contDiffOn_pderiv`), so every jet is
bounded uniformly over `[0,1] × K` for compact `K ⊆ Ω` (`exists_uniform_jet_bounds`), and `A`
has a uniform positive lower bound there (`exists_uniform_lower_bound`).

The motivating instance is the conformal family `A u = e^{uφ} A₀` (`PlaneFamily.conformal`).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial Fréchet derivative in the plane variable of a function of `(u, z)`. -/
def pderiv (F : ℝ × ℂ → E) (p : ℝ × ℂ) : ℂ →L[ℝ] E :=
  fderiv ℝ (fun y => F (p.1, y)) p.2

theorem contDiffAt_pderiv {F : ℝ × ℂ → E} {p : ℝ × ℂ} (hF : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (pderiv F) p := by
  unfold pderiv
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × ℂ) (y : ℂ) => F (q.1, y)) (p, p.2) := by
    have heq : (Function.uncurry fun (q : ℝ × ℂ) (y : ℂ) => F (q.1, y)) =
        F ∘ (fun r : (ℝ × ℂ) × ℂ => (r.1.1, r.2)) := rfl
    rw [heq]
    exact ContDiffAt.comp (x := (p, p.2)) (g := F) (by simpa using hF) (by fun_prop)
  exact h.fderiv contDiffAt_snd (by simp)

theorem contDiffOn_pderiv {F : ℝ × ℂ → E} {S : Set (ℝ × ℂ)} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) : ContDiffOn ℝ ∞ (pderiv F) S := fun p hp =>
  (contDiffAt_pderiv (hF.contDiffAt (hS.mem_nhds hp))).contDiffWithinAt

/-- A jointly continuous quantity is bounded on `[0,1] × K` for compact `K`. -/
theorem exists_bound_Icc_prod {G : ℝ × ℂ → ℝ} {S : Set (ℝ × ℂ)} (hG : ContinuousOn G S)
    {K : Set ℂ} (hK : IsCompact K) (hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ S) :
    ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, G (u, x) ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).bddAbove_image (hG.mono hsub)
  exact ⟨M, fun u hu x hx => hM (mem_image_of_mem G (mk_mem_prod hu hx))⟩

/-- A family of plane metrics, jointly smooth in `(u, z) ∈ ℝ × Ω`, positive for `u ∈ [0,1]`. -/
structure PlaneFamily (Ω : Opens ℂ) where
  A : ℝ → ℂ → ℝ
  joint : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => A p.1 p.2) (univ ×ˢ (Ω : Set ℂ))
  pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, 0 < A u z

namespace PlaneFamily

variable {Ω : Opens ℂ} (F : PlaneFamily Ω)

/-- The jointly smooth function `(u, z) ↦ A u z`. -/
def F₀ : ℝ × ℂ → ℝ := fun p => F.A p.1 p.2

theorem isOpen_dom (Ω : Opens ℂ) : IsOpen (univ ×ˢ (Ω : Set ℂ) : Set (ℝ × ℂ)) :=
  isOpen_univ.prod Ω.isOpen

theorem smooth (u : ℝ) : ContDiffOn ℝ ∞ (F.A u) Ω := by
  intro z hz
  have h := (F.joint.contDiffAt ((isOpen_dom Ω).mem_nhds (mk_mem_prod (mem_univ u) hz)))
  exact (h.comp z (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℂ => (u, y)) z)).contDiffWithinAt

theorem jet1_contDiffOn : ContDiffOn ℝ ∞ (pderiv F.F₀) (univ ×ˢ (Ω : Set ℂ)) :=
  contDiffOn_pderiv (isOpen_dom Ω) F.joint

theorem jet2_contDiffOn : ContDiffOn ℝ ∞ (pderiv (pderiv F.F₀)) (univ ×ˢ (Ω : Set ℂ)) :=
  contDiffOn_pderiv (isOpen_dom Ω) F.jet1_contDiffOn

theorem jet1_eq (u : ℝ) (x : ℂ) : fderiv ℝ (F.A u) x = pderiv F.F₀ (u, x) := rfl

theorem jet2_eq (u : ℝ) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (F.A u)) x = pderiv (pderiv F.F₀) (u, x) := rfl

/-- Uniform bounds for the value and the first two `z`-jets on `[0,1] × K`. -/
theorem exists_uniform_jet_bounds {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ M, 1 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      |F.A u x| ≤ M ∧ ‖fderiv ℝ (F.A u) x‖ ≤ M ∧
        ‖fderiv ℝ (fderiv ℝ (F.A u)) x‖ ≤ M := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ (Ω : Set ℂ) :=
    prod_mono (subset_univ _) hKΩ
  let G : ℝ × ℂ → ℝ := fun p => |F.F₀ p| + ‖pderiv F.F₀ p‖ + ‖pderiv (pderiv F.F₀) p‖
  have hG : ContinuousOn G (univ ×ˢ (Ω : Set ℂ)) :=
    (F.joint.continuousOn.abs.add F.jet1_contDiffOn.continuousOn.norm).add
      F.jet2_contDiffOn.continuousOn.norm
  obtain ⟨B, hB⟩ := exists_bound_Icc_prod hG hK hsub
  refine ⟨max B 1, le_max_right _ _, fun u hu x hx => ?_⟩
  have hb := (hB u hu x hx).trans (le_max_left B 1)
  have h₀ := abs_nonneg (F.A u x)
  have h₁ := norm_nonneg (fderiv ℝ (F.A u) x)
  have h₂ := norm_nonneg (fderiv ℝ (fderiv ℝ (F.A u)) x)
  change |F.A u x| + ‖fderiv ℝ (F.A u) x‖ + ‖fderiv ℝ (fderiv ℝ (F.A u)) x‖ ≤ max B 1 at hb
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A uniform positive lower bound on `[0,1] × K`. -/
theorem exists_uniform_lower_bound {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, a ≤ F.A u x := by
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun u _ x hx => by simp [he] at hx⟩
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ univ ×ˢ (Ω : Set ℂ) :=
    prod_mono (subset_univ _) hKΩ
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod hK).exists_isMinOn
    ((nonempty_Icc.2 zero_le_one).prod hne) (F.joint.continuousOn.mono hsub)
  refine ⟨F.F₀ p, F.pos p.1 hp.1 p.2 (hKΩ hp.2), fun u hu x hx => ?_⟩
  exact hmin (mk_mem_prod hu hx)

/-- Uniform two-sided bounds `a ≤ A u x ≤ b` on `[0,1] × K`. -/
theorem exists_uniform_range {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ a > 0, ∃ b, a ≤ b ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, a ≤ F.A u x ∧ F.A u x ≤ b := by
  obtain ⟨a, ha, hlo⟩ := F.exists_uniform_lower_bound hK hKΩ
  obtain ⟨M, hM, hb⟩ := F.exists_uniform_jet_bounds hK hKΩ
  refine ⟨min a 1, lt_min ha one_pos, M, (min_le_right _ _).trans hM, fun u hu x hx => ?_⟩
  exact ⟨(min_le_left _ _).trans (hlo u hu x hx), (le_abs_self _).trans (hb u hu x hx).1⟩

end PlaneFamily

/-- The conformal family `A u = e^{u φ} A₀` of a smooth positive chart metric. -/
def PlaneFamily.conformal {Ω : Opens ℂ} (φ A₀ : ℂ → ℝ) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hA₀ : ContDiffOn ℝ ∞ A₀ Ω) (hpos : ∀ z ∈ Ω, 0 < A₀ z) : PlaneFamily Ω where
  A u z := Real.exp (u * φ z) * A₀ z
  joint := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => φ p.2) (univ ×ˢ (Ω : Set ℂ)) :=
      hφ.comp contDiffOn_snd (fun p hp => hp.2)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => A₀ p.2) (univ ×ˢ (Ω : Set ℂ)) :=
      hA₀.comp contDiffOn_snd (fun p hp => hp.2)
    exact (Real.contDiff_exp.comp_contDiffOn (contDiffOn_fst.mul h1)).mul h2
  pos u _ z hz := mul_pos (Real.exp_pos _) (hpos z hz)

theorem PlaneFamily.conformal_A {Ω : Opens ℂ} (φ A₀ : ℂ → ℝ) (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hA₀ : ContDiffOn ℝ ∞ A₀ Ω) (hpos : ∀ z ∈ Ω, 0 < A₀ z) (u : ℝ) (z : ℂ) :
    (PlaneFamily.conformal φ A₀ hφ hA₀ hpos).A u z = Real.exp (u * φ z) * A₀ z := rfl

end ArithCoh.Archimedean.UniformHeat
