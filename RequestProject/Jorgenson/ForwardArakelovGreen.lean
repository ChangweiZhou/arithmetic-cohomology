module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Arakelov Green function (Jorgenson §7, Lang's normalization)

The Green function needs only two pieces of data on the surface X: a probability
measure µ (for Jorgenson, µ_ca of (7.1) or any µ) and the Laplacian Δ = d*d of µ,
given by its spectral decomposition. These are recorded in `LaplaceSpectrum`: a
Hilbert basis of L²(µ), indexed by `Option ι`, whose `none` vector is the
constant 1 and whose `some n` vectors are eigenfunctions with eigenvalues
λ_n > 0, together with their pointwise values φ_n(Q).

Lang's normalization: dd^c log G(·, Q) = µ - δ_Q and ∫ log G(·, Q) µ = 0. Since
dd^c f = -(1/4π) (Δf) µ, this is Δ log G(·, Q) = 4π (δ_Q - 1). Weakly, for every
eigenfunction φ_m: ∫ log G(·, Q) Δφ_m dµ = 4π φ_m(Q).

* `IsArakelovGreen`: the defining property (weak equation + normalization);
* `arakelovGreen`: the construction log G(·, Q) = 4π Σ_n φ_n(Q)/λ_n φ_n (in L²);
* `arakelovGreen_isArakelovGreen`: it has the defining property;
* `IsArakelovGreen.unique`: it is the only such function;
* `arakelovGreen_symm`: ⟨log G(·,Q), φ_m⟩ λ_m = 4π φ_m(Q), i.e. the kernel is symmetric
  in the spectral sense Σ φ_n(P) φ_n(Q)/λ_n;
* `arakelovNormOP`, `arakelovNormK`: the Arakelov metrics (7.2), (7.3) built from G.
-/

@[expose] public noncomputable section

open MeasureTheory Real
open scoped InnerProductSpace

namespace ArithCoh.Jorgenson.ArakelovGreen

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Spectral data of the Laplacian Δ = d*d of a probability measure μ. -/
structure LaplaceSpectrum (ι : Type*) where
  /-- Hilbert basis of L²(μ): `none` is the constant 1, `some n` the eigenfunctions -/
  b : HilbertBasis (Option ι) ℝ (Lp ℝ 2 μ)
  const : b none = (memLp_const (1 : ℝ)).toLp (fun _ : X => (1 : ℝ))
  /-- eigenvalues -/
  ev : ι → ℝ
  ev_pos : ∀ n, 0 < ev n
  /-- pointwise eigenfunctions, with b (some n) their L² class -/
  φ : ι → X → ℝ
  φ_memLp : ∀ n, MemLp (φ n) 2 μ
  φ_class : ∀ n, b (some n) = (φ_memLp n).toLp (φ n)

variable {μ} {ι : Type*} (D : LaplaceSpectrum μ ι)

/-- The Green function log G(·, Q) as an element of L²(μ) satisfies
Δ log G = 4π(δ_Q - 1) weakly and has mean zero: its coefficients are
⟨1, g⟩ = 0 and ⟨φ_m, g⟩ = 4π φ_m(Q)/λ_m (the weak equation tested on φ_m,
since Δφ_m = λ_m φ_m and Δ is symmetric). -/
def IsArakelovGreen (Q : X) (g : Lp ℝ 2 μ) : Prop :=
  ⟪D.b none, g⟫_ℝ = 0 ∧ ∀ m, D.ev m * ⟪D.b (some m), g⟫_ℝ = 4 * π * D.φ m Q

/-- The coefficient sequence 4π φ_n(Q)/λ_n (zero on the constant). -/
def coeff (Q : X) : Option ι → ℝ
  | none => 0
  | some n => 4 * π * D.φ n Q / D.ev n

/-- Points at which the Green function lies in L²: Σ_n φ_n(Q)²/λ_n² < ∞ (true at
every point of a compact surface; it is the finiteness of the iterated Green
kernel on the diagonal). -/
def GoodPoint (Q : X) : Prop := Memℓp (coeff D Q) 2

/-- **The Arakelov Green function** log G(·, Q) = 4π Σ_n φ_n(Q)/λ_n φ_n. -/
def arakelovGreen (Q : X) (hQ : GoodPoint D Q) : Lp ℝ 2 μ :=
  D.b.repr.symm ⟨coeff D Q, hQ⟩

theorem inner_arakelovGreen (Q : X) (hQ : GoodPoint D Q) (i : Option ι) :
    ⟪D.b i, arakelovGreen D Q hQ⟫_ℝ = coeff D Q i := by
  rw [← D.b.repr_apply_apply, arakelovGreen, LinearIsometryEquiv.apply_symm_apply]

theorem arakelovGreen_isArakelovGreen (Q : X) (hQ : GoodPoint D Q) :
    IsArakelovGreen D Q (arakelovGreen D Q hQ) := by
  refine ⟨by rw [inner_arakelovGreen]; rfl, fun m => ?_⟩
  rw [inner_arakelovGreen]
  simp only [coeff]
  field_simp [(D.ev_pos m).ne']

/-- **Uniqueness**: the defining property determines the Green function. -/
theorem IsArakelovGreen.unique {Q : X} {g : Lp ℝ 2 μ} (hg : IsArakelovGreen D Q g)
    (hQ : GoodPoint D Q) : g = arakelovGreen D Q hQ := by
  apply D.b.repr.injective
  ext i
  rw [D.b.repr_apply_apply, D.b.repr_apply_apply, inner_arakelovGreen]
  rcases i with _ | m
  · exact hg.1
  · have := hg.2 m
    simp only [coeff]
    field_simp [(D.ev_pos m).ne']
    linarith

/-- Mean zero, in integral form: ∫ log G(P, Q) dμ(P) = 0. -/
theorem integral_arakelovGreen (Q : X) (hQ : GoodPoint D Q) :
    ∫ P, arakelovGreen D Q hQ P ∂μ = 0 := by
  have h := inner_arakelovGreen D Q hQ none
  rw [D.const, L2.inner_def] at h
  have h0 : coeff D Q none = 0 := rfl
  rw [h0] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_const (p := 2) (1 : ℝ)).coeFn_toLp (μ := μ)] with P hP
  simp

/-- The weak equation in integral form: ∫ log G(P, Q) Δφ_m(P) dμ(P) = 4π φ_m(Q),
with Δφ_m = λ_m φ_m. -/
theorem weak_equation (Q : X) (hQ : GoodPoint D Q) (m : ι) :
    ∫ P, arakelovGreen D Q hQ P * (D.ev m * D.φ m P) ∂μ = 4 * π * D.φ m Q := by
  have h := (arakelovGreen_isArakelovGreen D Q hQ).2 m
  rw [D.φ_class, L2.inner_def] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(D.φ_memLp m).coeFn_toLp] with P hP
  simp only [hP, RCLike.inner_apply, conj_trivial]
  ring

/-- Spectral symmetry: λ_m ⟨φ_m, log G(·, Q)⟩ / 4π = φ_m(Q), so the kernel is
Σ_n φ_n(P) φ_n(Q)/λ_n (times 4π), symmetric in P and Q. -/
theorem arakelovGreen_symm (P Q : X) (hP : GoodPoint D P) (hQ : GoodPoint D Q) (m : ι) :
    D.φ m Q * ⟪D.b (some m), arakelovGreen D P hP⟫_ℝ =
      D.φ m P * ⟪D.b (some m), arakelovGreen D Q hQ⟫_ℝ := by
  rw [inner_arakelovGreen, inner_arakelovGreen]
  simp only [coeff]
  ring

/-- (7.2): the Arakelov norm of the canonical section 1_P of O(P) at Q, from a
pointwise representative g(P, Q) of log G: ‖1_P(Q)‖² = G(P, Q) = exp(log G). -/
def arakelovNormOP (logG : X → X → ℝ) (P Q : X) : ℝ := Real.exp (logG P Q)

/-- (7.3): the Arakelov norm of dz at P in a chart z, as the limit of
|z(Q) - z(P)|² / G(P, Q) as Q → P. -/
def arakelovNormK [TopologicalSpace X] (logG : X → X → ℝ) (z : X → ℂ) (P : X) : ℝ :=
  limUnder (nhdsWithin P {P}ᶜ) fun Q => ‖z Q - z P‖ ^ 2 / arakelovNormOP logG P Q

end ArithCoh.Jorgenson.ArakelovGreen
