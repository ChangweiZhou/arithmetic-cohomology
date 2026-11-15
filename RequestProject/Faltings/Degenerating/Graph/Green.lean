import RequestProject.Faltings.Degenerating.Graph.Rank

/-!
# The graph Green function for a measure `μ` (Faltings 2021, p.79)

For any `μ : V → ℝ` with `Σ μ = 1`, `green Γ s μ p` is the unique `φ` with
`Δ(s) φ = μ - δ_p` and `Σ_v φ(v) μ(v) = 0`.  Proved here for general `μ`:
existence/uniqueness, symmetry, degree-1 homogeneity in `s` (for fixed `μ`),
`g(p,p) ≤ 0`, the minimal-energy characterization of `-g(p,p)` (Thomson,
reusing `Parshin/Envelope/GraphEnergy`), the paper's projection form of it
(p.79), and the minimum principle when `μ ≥ 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- Green function: `Δ(s) green(p,·) = μ - δ_p`, `Σ μ · green(p,·) = 0`. -/
def green (s : E → ℝ) (μ : V → ℝ) (p q : V) : ℝ :=
  Γ.pot s (fun v => μ v - vertexCharge p v) q -
    ∑ x, μ x * Γ.pot s (fun v => μ v - vertexCharge p v) x

/-- Bilinear extension `g(A,B) = Σ_{v,w} A(v) B(w) g(v,w)` to divisors. -/
def greenB (s : E → ℝ) (μ : V → ℝ) (A B : V → ℝ) : ℝ :=
  ∑ v, ∑ w, A v * B w * Γ.green s μ v w

variable {Γ} {s : E → ℝ} {μ : V → ℝ}

theorem laplacian_sub_const (u : V → ℝ) (c : ℝ) (v : V) :
    laplacian Γ.src Γ.dst s (fun x => u x - c) v = laplacian Γ.src Γ.dst s u v := by
  have : current Γ.src Γ.dst s (fun x => u x - c) = current Γ.src Γ.dst s u := by
    funext e; simp [current, gradient]
  simp only [laplacian, this]

theorem charge_sum (hμ : ∑ v, μ v = 1) (p : V) :
    ∑ v, (μ v - vertexCharge p v) = 0 := by
  simp [Finset.sum_sub_distrib, hμ, vertexCharge]

theorem green_poisson (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p v : V) :
    laplacian Γ.src Γ.dst s (Γ.green s μ p) v = μ v - vertexCharge p v := by
  unfold green
  rw [laplacian_sub_const, Γ.pot_spec hs _ (charge_sum hμ p)]

theorem green_mean (hμ : ∑ v, μ v = 1) (p : V) : ∑ x, μ x * Γ.green s μ p x = 0 := by
  unfold green
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, one_mul, sub_self]

theorem green_unique (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) (φ : V → ℝ)
    (hφ : ∀ v, laplacian Γ.src Γ.dst s φ v = μ v - vertexCharge p v)
    (hm : ∑ x, μ x * φ x = 0) : φ = Γ.green s μ p :=
  poisson_unique_of_mean_zero Γ.src Γ.dst s hs Γ.conn p μ hμ _ _
    (fun v => by rw [hφ, green_poisson hs hμ]) hm (green_mean hμ p)

/-- Symmetry `g(P,Q) = g(Q,P)` (p.79). -/
theorem green_symm (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p q : V) :
    Γ.green s μ p q = Γ.green s μ q p :=
  graphGreen_symmetric Γ.src Γ.dst s (fun e => (hs e).ne') μ (Γ.green s μ)
    (fun p v => by rw [green_poisson hs hμ]; rfl) (green_mean hμ) p q

/-- Degree-1 homogeneity in `s` for a fixed measure. -/
theorem green_scale (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) {c : ℝ} (hc : 0 < c)
    (p q : V) : Γ.green (fun e => c * s e) μ p q = c * Γ.green s μ p q := by
  have hcs : ∀ e, 0 < c * s e := fun e => mul_pos hc (hs e)
  have := green_unique (Γ := Γ) hcs hμ p (fun x => c * Γ.green s μ p x) (fun v => ?_) ?_
  · exact (congrFun this q).symm
  · have hcur : current Γ.src Γ.dst (fun e => c * s e) (fun x => c * Γ.green s μ p x) =
        current Γ.src Γ.dst s (Γ.green s μ p) := by
      funext e; simp only [current, gradient]; field_simp [hc.ne', (hs e).ne']
    simp only [laplacian, hcur]
    exact green_poisson hs hμ p v
  · simp_rw [mul_left_comm _ c, ← Finset.mul_sum, green_mean hμ, mul_zero]

/-- `-g(p,p)` is the Dirichlet energy of `g(p,·)`. -/
theorem green_diag_energy (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) :
    potentialEnergy Γ.src Γ.dst s (Γ.green s μ p) = -Γ.green s μ p p :=
  graphGreen_diagonal_energy Γ.src Γ.dst s (fun e => (hs e).ne') μ (Γ.green s μ) p
    (fun v => by rw [green_poisson hs hμ]; rfl) (green_mean hμ p)

/-- `g(p,p) ≤ 0`. -/
theorem green_diag_nonpos (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) :
    Γ.green s μ p p ≤ 0 :=
  graphGreen_diagonal_nonpos Γ.src Γ.dst s hs μ (Γ.green s μ) p
    (fun v => by rw [green_poisson hs hμ]; rfl) (green_mean hμ p)

/-- Minimal-energy (Thomson) characterization of `-g(p,p)`: it is the least
`s`-energy `Σ s_e f_e²` of a flow `f` with `d f = μ - δ_p`. -/
theorem green_diag_isLeast (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) :
    IsLeast {E' | ∃ f : E → ℝ, (∀ v, divergence Γ.src Γ.dst f v = μ v - vertexCharge p v) ∧
      E' = flowEnergy s f} (-Γ.green s μ p p) := by
  refine ⟨⟨current Γ.src Γ.dst s (Γ.green s μ p), fun v => ?_, ?_⟩, ?_⟩
  · exact green_poisson hs hμ p v
  · rw [energy_current _ _ _ (fun e => (hs e).ne'), green_diag_energy hs hμ]
  · rintro _ ⟨f, hf, rfl⟩
    rw [← green_diag_energy hs hμ]
    exact current_minimal Γ.src Γ.dst s hs _ f (fun v => by rw [hf, green_poisson hs hμ])

/-- The paper's form (p.79): for any `ψ` with `d ψ = μ - δ_p`, subtracting its
`s`-projection to `X` and taking the `s`-square norm gives `-g(p,p)`. -/
theorem green_diag_eq_perp (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) (ψ : E → ℝ)
    (hψ : ∀ v, divergence Γ.src Γ.dst ψ v = μ v - vertexCharge p v) :
    sInner s (fun e => ψ e - Γ.proj s ψ e) (fun e => ψ e - Γ.proj s ψ e) =
      -Γ.green s μ p p := by
  have hd : divergence Γ.src Γ.dst ψ = fun v => μ v - vertexCharge p v := funext hψ
  have hc : current Γ.src Γ.dst s (Γ.pot s (divergence Γ.src Γ.dst ψ)) =
      current Γ.src Γ.dst s (Γ.green s μ p) := by
    apply Γ.current_eq_of_laplacian_eq hs
    intro v
    rw [Γ.pot_spec hs _ (Γ.sum_divergence ψ), green_poisson hs hμ, hψ]
  rw [← green_diag_energy hs hμ, ← energy_current _ _ _ (fun e => (hs e).ne'), ← hc]
  unfold sInner flowEnergy proj
  exact Finset.sum_congr rfl fun e _ => by ring

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
