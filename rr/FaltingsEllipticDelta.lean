import FaltingsIfaceDelta
import RequestProject.Faltings.Elliptic.TorusDelta
import RequestProject.Faltings.Elliptic.TorusGreenUnique

/-! # d5 at `g = 1`: Faltings' Lemma (c) on an elliptic fibre (row E05, milestone M20b)

Faltings p. 417: at `g = 1`, d5's defining identity (p. 402) reads
`‖θ‖(τ, z + (1+τ)/2) = exp(-δ/8) · ‖dz/√b‖ · G(0, z)`, and Lemma (c) gives
`δ(X) = -log‖Δ‖(τ) - 8 log(2π)`.

This file builds the `g = 1` instance of d5's `FaltingsDeltaSpec` from the torus results of
M20b (`TorusDelta.lean`), **conditional on the identification data** of decision 11, collected in
`FaltingsEllipticTorusModel`: a uniformization `C/⟨1, τ⟩ → X_σ(ℂ)` under which
* the built Green function `complexFibreMultiplicativeGreen` is `exp g_τ` (E03, closed in M20d),
* the Θ lane's `thetaNorm` is `‖θ‖(τ, P - Q + (1+τ)/2)` (D02 at `g = 1`, M20d),
* the Arakelov norm `detNorm` of the orthonormal differential `dz/√b` is `‖dz/√b‖` (E04 with
  G05's `residueMetric`, M20d).

The model is a hypothesis, not a `FaltingsDeltaSpec`: its fields are equalities between the
fibre's objects and explicit torus functions, and the value of `δ` is not a field (rule (f)3).
Main results: `faltingsEllipticDeltaSpec` (the instance) and `faltingsElliptic_faltingsDelta_eq`
(`faltingsDelta = -log‖Δ‖(τ) - 8 log 2π`).

Not a `module`: it imports the non-module d5 file `FaltingsIfaceDelta`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Noether
open scoped Real
open Filter Topology MeasureTheory InnerProductSpace Laplacian

namespace ArithCoh.Faltings.Elliptic

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsEllipticDeltaTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (thetaNorm : (Fin 1 → ComplexRationalPoint C σ) → ComplexRationalPoint C σ → ℝ)
  (detNorm : (Fin 1 → ComplexRationalPoint C σ) → ℝ)

/-- The identification data of decision 11 for an elliptic complex fibre `X_σ ≅ C/⟨1, τ⟩`
(supplied by M20d). -/
structure FaltingsEllipticTorusModel where
  τ : ℂ
  im_pos : 0 < τ.im
  coord : ℂ → ComplexRationalPoint C σ
  coord_surjective : Function.Surjective coord
  coord_eq_iff : ∀ z w, coord z = coord w ↔ ∃ j k : ℤ, z - w = j + k * τ
  green : ∀ z w, coord z ≠ coord w →
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (coord z) (coord w) =
      Real.exp (faltingsEllipticTorusGreen τ (z - w))
  theta : ∀ z w, thetaNorm (fun _ => coord z) (coord w) =
    faltingsEllipticThetaNorm τ (z - w + (1 + τ) / 2)
  det : ∀ z, detNorm (fun _ => coord z) = faltingsEllipticDzNorm τ / Real.sqrt τ.im

variable {C σ hSmooth P A hConnected thetaNorm detNorm}

theorem FaltingsEllipticTorusModel.not_mem_lattice
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm) {z w : ℂ}
    (h : M.coord z ≠ M.coord w) : ∀ j k : ℤ, z - w ≠ j + k * M.τ :=
  fun j k hjk => h ((M.coord_eq_iff z w).2 ⟨j, k, hjk⟩)

theorem FaltingsEllipticTorusModel.thetaNorm_pos
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm) {z w : ℂ}
    (h : M.coord z ≠ M.coord w) : 0 < thetaNorm (fun _ => M.coord z) (M.coord w) := by
  rw [M.theta]
  refine faltingsEllipticThetaNorm_pos M.im_pos ?_
  rw [add_comm]
  exact faltingsElliptic_theta_odd_ne_zero M.im_pos (M.not_mem_lattice h)

theorem FaltingsEllipticTorusModel.detNorm_pos
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm) (z : ℂ) :
    0 < detNorm (fun _ => M.coord z) := by
  rw [M.det, faltingsEllipticDzNorm_div_sqrt M.im_pos]
  have := faltingsEllipticEtaNorm_pos M.im_pos
  positivity

theorem FaltingsEllipticTorusModel.fun_eq
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm)
    (Pt : Fin 1 → ComplexRationalPoint C σ) :
    ∃ z, Pt = fun _ => M.coord z := by
  obtain ⟨z, hz⟩ := M.coord_surjective (Pt 0)
  refine ⟨z, funext fun j => ?_⟩
  rw [Fin.fin_one_eq_zero j, hz]

/-- At `g = 1` the ratio `R(P, Q)` of p. 402 is `‖det‖ · G(P, Q)`. -/
theorem faltingsElliptic_deltaRatio_one (Pt : Fin 1 → ComplexRationalPoint C σ)
    (Q : ComplexRationalPoint C σ) :
    faltingsDeltaRatio C σ hSmooth P A hConnected 1 detNorm Pt Q =
      detNorm Pt * complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (Pt 0) Q := by
  unfold faltingsDeltaRatio
  simp

/-- **The `g = 1` instance of d5** (from the torus model): `δ = 8(c + log‖dz/√b‖)`,
`c = -log‖η‖`. -/
def faltingsEllipticDeltaSpec
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm) :
    FaltingsDeltaSpec C σ hSmooth P A hConnected 1 thetaNorm detNorm where
  delta := faltingsEllipticTorusDelta M.τ
  exists_general := by
    have hne : M.coord (1 / 2) ≠ M.coord 0 := by
      rw [Ne, M.coord_eq_iff]
      rintro ⟨j, k, h⟩
      have him := congrArg Complex.im h
      have hre := congrArg Complex.re h
      simp at him hre
      rcases him with hk | hb
      · subst hk
        simp at hre
        have h2 : (2 : ℝ) * j = 1 := by linarith
        have : (2 : ℤ) * j = 1 := by exact_mod_cast h2
        omega
      · exact absurd hb M.im_pos.ne'
    refine ⟨fun _ => M.coord 0, M.coord (1 / 2), ?_, ?_, ?_, ?_⟩
    · exact M.thetaNorm_pos hne.symm
    · exact M.detNorm_pos 0
    · intro a b _; exact Subsingleton.elim a b
    · intro j; exact hne
  formula := by
    intro Pt Q hgen
    obtain ⟨z, rfl⟩ := M.fun_eq Pt
    obtain ⟨w, rfl⟩ := M.coord_surjective Q
    have hne : M.coord z ≠ M.coord w := fun h => hgen.2.2.2 0 h.symm
    rw [faltingsElliptic_deltaRatio_one, M.theta, M.det, M.green z w hne,
      faltingsEllipticThetaNorm_eq_delta M.im_pos (M.not_mem_lattice hne)]
    ring

/-- **Lemma (c)** (p. 417) through d5: `faltingsDelta = -log‖Δ‖(τ) - 8 log(2π)`. -/
theorem faltingsElliptic_faltingsDelta_eq
    (M : FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm) :
    faltingsDelta C σ hSmooth P A hConnected 1 thetaNorm detNorm =
      -Real.log (faltingsEllipticDeltaNorm M.τ) - 8 * Real.log (2 * π) := by
  rw [← (faltingsEllipticDeltaSpec M).unique]
  exact faltingsEllipticTorusDelta_eq M.im_pos

/-! ### Deriving the Green field from intrinsic properties (E03 uniqueness) -/

variable (C σ hSmooth P A hConnected thetaNorm detNorm) in
/-- The model with the field `green` replaced by intrinsic properties of the fibre's Green
function read in the torus coordinate: for each pole `coord z`, the pullback
`H_z(u) = log G(coord z, coord(z + u))` has the curvature `-2π/b`, a logarithmic singularity at
`0`, and mean zero. By `faltingsEllipticTorusGreen_eq_of_isGreen` this forces
`G = exp g_τ` (`FaltingsEllipticTorusData.toModel`). -/
structure FaltingsEllipticTorusData where
  τ : ℂ
  im_pos : 0 < τ.im
  coord : ℂ → ComplexRationalPoint C σ
  coord_surjective : Function.Surjective coord
  coord_eq_iff : ∀ z w, coord z = coord w ↔ ∃ j k : ℤ, z - w = j + k * τ
  greenReg : ∀ z u, (∀ j k : ℤ, u ≠ j + k * τ) →
    ContDiffAt ℝ 2 (fun u => Real.log
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (coord z) (coord (z + u)))) u ∧
    Δ (fun u => Real.log
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (coord z) (coord (z + u)))) u =
      -2 * π / τ.im
  greenSing : ∀ z, ∃ k : ℂ → ℝ, ContDiffAt ℝ 2 k 0 ∧ ∀ᶠ u in 𝓝[≠] (0 : ℂ),
    Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (coord z) (coord (z + u)))
      = Real.log ‖u‖ + k u
  greenMean : ∀ z, ∫ x, Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
    (coord z) (coord (z + ((x 0 : ℂ) + (x 1 : ℂ) * τ)))) ∂(ArithCoh.Theta.cubeMeasure (Fin 2)) = 0
  theta : ∀ z w, thetaNorm (fun _ => coord z) (coord w) =
    faltingsEllipticThetaNorm τ (z - w + (1 + τ) / 2)
  det : ∀ z, detNorm (fun _ => coord z) = faltingsEllipticDzNorm τ / Real.sqrt τ.im

/-- **E03 identification**: the Green function of the elliptic fibre is `exp g_τ`. -/
theorem FaltingsEllipticTorusData.green
    (D : FaltingsEllipticTorusData C σ hSmooth P A hConnected thetaNorm detNorm) (z w : ℂ)
    (hne : D.coord z ≠ D.coord w) :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (D.coord z) (D.coord w) =
      Real.exp (faltingsEllipticTorusGreen D.τ (z - w)) := by
  set H : ℂ → ℝ := fun u => Real.log
    (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (D.coord z) (D.coord (z + u)))
  have hper : ∀ c : ℂ, (∃ j k : ℤ, c = j + k * D.τ) → Function.Periodic H c := by
    rintro c ⟨j, k, hc⟩ u
    simp only [H]
    congr 2
    exact (D.coord_eq_iff _ _).2 ⟨j, k, by rw [hc]; ring⟩
  have h1 := hper 1 ⟨1, 0, by simp⟩
  have h2 := hper D.τ ⟨0, 1, by simp⟩
  obtain ⟨k, hk, hsing⟩ := D.greenSing z
  have hid := faltingsEllipticTorusGreen_eq_of_isGreen D.im_pos h1 h2 (D.greenReg z) hk hsing
    (D.greenMean z)
  have hoff : ∀ j k : ℤ, w - z ≠ j + k * D.τ := fun j k h =>
    hne ((D.coord_eq_iff _ _).2 ⟨-j, -k, by push_cast; linear_combination -h⟩)
  have hpos := complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected (D.coord z)
    (D.coord w) (Ne.symm hne)
  have hH : H (w - z) = Real.log
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected (D.coord z) (D.coord w)) := by
    simp only [H, add_sub_cancel]
  rw [← Real.exp_log hpos, ← hH, hid _ hoff, ← faltingsEllipticTorusGreen_neg D.im_pos, neg_sub]

/-- The data determine the model of the d5 instance (the field `green` is derived). -/
def FaltingsEllipticTorusData.toModel
    (D : FaltingsEllipticTorusData C σ hSmooth P A hConnected thetaNorm detNorm) :
    FaltingsEllipticTorusModel C σ hSmooth P A hConnected thetaNorm detNorm where
  τ := D.τ
  im_pos := D.im_pos
  coord := D.coord
  coord_surjective := D.coord_surjective
  coord_eq_iff := D.coord_eq_iff
  green := D.green
  theta := D.theta
  det := D.det

/-- Lemma (c) from the intrinsic data. -/
theorem faltingsElliptic_faltingsDelta_eq_of_data
    (D : FaltingsEllipticTorusData C σ hSmooth P A hConnected thetaNorm detNorm) :
    faltingsDelta C σ hSmooth P A hConnected 1 thetaNorm detNorm =
      -Real.log (faltingsEllipticDeltaNorm D.τ) - 8 * Real.log (2 * π) :=
  faltingsElliptic_faltingsDelta_eq D.toModel

end ArithCoh.Faltings.Elliptic
