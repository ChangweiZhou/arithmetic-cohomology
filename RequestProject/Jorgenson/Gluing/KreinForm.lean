module

public import RequestProject.Jorgenson.Gluing.NuclearOperators
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The abstract Krein resolvent formula for a form decoupled along a trace map (item B4a)

The core functional-analytic step of the gluing route (`docs/Jorgenson/DESIGN_SPIKE_C3C4.md`,
§2.2(b), item B4a), in the form-level setting: no unbounded operators, everything is a bounded
operator obtained from Lax–Milgram (`IsCoercive.continuousLinearEquivOfBilin`, real only).

**Setting (`FormData`).** Real Hilbert spaces `V` (form domain, e.g. `H¹(M)`), `B` (boundary,
e.g. `H^{1/2}(Σ)`), `H` (ambient, e.g. `L²(M)`); a bounded symmetric coercive bilinear form
`a` on `V`; a bounded *surjective* trace map `γ : V → B`; a bounded map `ι : V → H`.
With `Q : V ≃ V` the Lax–Milgram operator (`⟪Q u, v⟫ = a u v`), `V₀ = ker γ`, `J₀ : V₀ → V`:

* `resolvent`  `G = ι Q⁻¹ ι*` : `G f = ι u` where `a(u, v) = ⟪f, ι v⟫` for all `v ∈ V`
  (`resolvent_spec`), i.e. `G = (A + λ)⁻¹` in the form sense;
* `dirichletResolvent`  `G_D = ι J₀ Q₀⁻¹ J₀* ι*` : the same problem on `V₀` (the form restricted
  to the kernel of the trace map, `dirichletResolvent_spec`);
* `ext`  `E : B → V`, the `a`-harmonic extension: `γ (E φ) = φ` and `a(E φ, v) = 0` for
  `v ∈ V₀` (`γ_ext`, `ext_harmonic`, unique by `eq_ext_of_harmonic`);
* `poisson`  `P = ι E` and `dtn`  `R = E* Q E` (`⟪R φ, ψ⟫ = a(E φ, E ψ)`, the summed DtN
  operator); `R` is coercive (`dtn_coercive`) with inverse `dtnInv`.

**Krein formula** (`krein`): `G − G_D = P R⁻¹ P*`.

**Trace identity** (`isNuclear_resolvent_sub`, `trace_resolvent_sub`): if `P` is
Hilbert–Schmidt (equivalently, by `isHilbertSchmidt_poisson_of_isNuclear`, if `G − G_D` is
trace class), then `G − G_D` and `P* P` are nuclear and `Tr(G − G_D) = Tr(R⁻¹ P* P)`.

**The λ-family (`ClosedForm`).** A bounded symmetric nonnegative form `q` on `V` which is
*closed*: `c ‖u‖² ≤ q(u,u) + ‖ι u‖²`. For `λ > 0`, `q_λ = q + λ ⟪ι ·, ι ·⟫` is coercive
(`toFormData`). Then (`ClosedForm.dtn_sub`) the exact identity
`R_μ − R_λ = (μ − λ) P_λ* P_μ`, the Lipschitz bound `‖P_μ − P_λ‖ ≤ K |μ − λ|`
(`ClosedForm.norm_poisson_sub_le`), and hence `dR/dλ = P* P` (`ClosedForm.hasDerivAt_dtn`).
Final statements: `ClosedForm.krein`, `ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv`
(`Tr(G_λ − G_{D,λ}) = Tr(R(λ)⁻¹ R′(λ))`, assuming `G_λ − G_{D,λ}` trace class).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Krein

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Data of the abstract Krein lemma: a bounded symmetric coercive form `a` on `V`, a bounded
surjective trace map `γ : V → B`, and a bounded map `ι : V → H` into the ambient space. -/
structure FormData (V B H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The form. -/
  a : V →L[ℝ] V →L[ℝ] ℝ
  coercive : IsCoercive a
  symm : ∀ u v, a u v = a v u
  /-- The trace (boundary restriction) map. -/
  γ : V →L[ℝ] B
  surj : Function.Surjective γ
  /-- The embedding of the form domain into the ambient Hilbert space. -/
  ι : V →L[ℝ] H

namespace FormData

variable (S : FormData V B H)

/-- The Dirichlet form domain `V₀ = ker γ`. -/
def V₀ : Submodule ℝ V := LinearMap.ker (S.γ : V →ₗ[ℝ] B)

theorem mem_V₀ {u : V} : u ∈ S.V₀ ↔ S.γ u = 0 := Iff.rfl

instance completeSpace_V₀ : CompleteSpace S.V₀ :=
  completeSpace_coe_iff_isComplete.2 (S.γ.isClosed_ker.isComplete)

/-- The inclusion `J₀ : V₀ → V`. -/
def J₀ : S.V₀ →L[ℝ] V := S.V₀.subtypeL

/-- The Lax–Milgram operator `Q`: `⟪Q u, v⟫ = a u v`. -/
def Q : V ≃L[ℝ] V := S.coercive.continuousLinearEquivOfBilin

theorem inner_Q (u v : V) : ⟪S.Q u, v⟫_ℝ = S.a u v :=
  S.coercive.continuousLinearEquivOfBilin_apply u v

/-- The restricted (Dirichlet) form on `V₀`. -/
def a₀ : S.V₀ →L[ℝ] S.V₀ →L[ℝ] ℝ := S.a.bilinearComp S.J₀ S.J₀

theorem a₀_apply (u v : S.V₀) : S.a₀ u v = S.a u v := rfl

theorem coercive₀ : IsCoercive S.a₀ := by
  obtain ⟨C, hC, h⟩ := S.coercive
  exact ⟨C, hC, fun u => by simpa [a₀_apply] using h u⟩

/-- The Lax–Milgram operator of the Dirichlet form. -/
def Q₀ : S.V₀ ≃L[ℝ] S.V₀ := S.coercive₀.continuousLinearEquivOfBilin

theorem inner_Q₀ (u v : S.V₀) : ⟪S.Q₀ u, v⟫_ℝ = S.a u v :=
  S.coercive₀.continuousLinearEquivOfBilin_apply u v

theorem coercive_bound : ∃ C, 0 < C ∧ ∀ u, C * ‖u‖ ^ 2 ≤ S.a u u := by
  obtain ⟨C, hC, h⟩ := S.coercive
  exact ⟨C, hC, fun u => by simpa [sq, mul_assoc] using h u⟩

/-- A vector with `a(u,u) = 0` vanishes. -/
theorem eq_zero_of_a_self {u : V} (h : S.a u u = 0) : u = 0 := by
  obtain ⟨C, hC, hb⟩ := S.coercive_bound
  have := hb u
  rw [h] at this
  have : ‖u‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg u])

/-! #### Resolvents -/

/-- The resolvent `G = ι Q⁻¹ ι*`. -/
def resolvent : H →L[ℝ] H :=
  S.ι.comp ((S.Q.symm : V →L[ℝ] V).comp (adjoint S.ι))

/-- The form solution of `a(u, v) = ⟪f, ι v⟫`. -/
def sol (f : H) : V := S.Q.symm (adjoint S.ι f)

theorem a_sol (f : H) (v : V) : S.a (S.sol f) v = ⟪f, S.ι v⟫_ℝ := by
  rw [← S.inner_Q, sol, ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left]

/-- `G f = ι u`, where `u ∈ V` is the unique solution of `a(u, v) = ⟪f, ι v⟫` for all `v`. -/
theorem resolvent_spec (f : H) {u : V} (hu : ∀ v, S.a u v = ⟪f, S.ι v⟫_ℝ) :
    S.resolvent f = S.ι u := by
  have : u = S.sol f := by
    have h : ∀ v, S.a (u - S.sol f) v = 0 := fun v => by
      rw [map_sub, ContinuousLinearMap.sub_apply, hu, S.a_sol, sub_self]
    exact sub_eq_zero.1 (S.eq_zero_of_a_self (h _))
  rw [this]; rfl

/-- The Dirichlet resolvent `G_D = ι J₀ Q₀⁻¹ J₀* ι*`. -/
def dirichletResolvent : H →L[ℝ] H :=
  S.ι.comp (S.J₀.comp ((S.Q₀.symm : S.V₀ →L[ℝ] S.V₀).comp
    ((adjoint S.J₀).comp (adjoint S.ι))))

/-- The Dirichlet form solution. -/
def solD (f : H) : S.V₀ := S.Q₀.symm (adjoint S.J₀ (adjoint S.ι f))

theorem a_solD (f : H) (v : S.V₀) : S.a (S.solD f) v = ⟪f, S.ι v⟫_ℝ := by
  rw [← S.inner_Q₀, solD, ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left,
    adjoint_inner_left]
  rfl

/-- `G_D f = ι u`, where `u ∈ V₀` solves `a(u, v) = ⟪f, ι v⟫` for all `v ∈ V₀`. -/
theorem dirichletResolvent_spec (f : H) {u : S.V₀} (hu : ∀ v : S.V₀, S.a u v = ⟪f, S.ι v⟫_ℝ) :
    S.dirichletResolvent f = S.ι u := by
  have : u = S.solD f := by
    have h : S.a ((u : V) - S.solD f) ((u : V) - S.solD f) = 0 := by
      have := hu (u - S.solD f)
      have h2 := S.a_solD f (u - S.solD f)
      simp only [Submodule.coe_sub] at this h2
      rw [map_sub S.a, ContinuousLinearMap.sub_apply, this, h2, sub_self]
    have := S.eq_zero_of_a_self h
    exact Subtype.ext (sub_eq_zero.1 this)
  rw [this]; rfl

/-! #### A bounded right inverse of the trace map -/

/-- `γ` restricted to `V₀ᗮ`. -/
def γPerp : S.V₀ᗮ →L[ℝ] B := S.γ.comp S.V₀ᗮ.subtypeL

theorem γPerp_ker : LinearMap.ker (S.γPerp : S.V₀ᗮ →ₗ[ℝ] B) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro z hz
  have h1 : (z : V) ∈ S.V₀ := hz
  have h2 : (z : V) ∈ S.V₀ ⊓ S.V₀ᗮ := ⟨h1, z.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h2
  exact Subtype.ext h2

theorem γPerp_range : LinearMap.range (S.γPerp : S.V₀ᗮ →ₗ[ℝ] B) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro φ
  obtain ⟨v, rfl⟩ := S.surj φ
  obtain ⟨y, hy, z, hz, rfl⟩ := S.V₀.exists_add_mem_mem_orthogonal v
  refine ⟨⟨z, hz⟩, ?_⟩
  have : S.γ y = 0 := hy
  simp [γPerp, map_add, this]

/-- A bounded right inverse `S : B → V` of `γ` (through `V₀ᗮ`, by the open mapping theorem). -/
def rightInv : B →L[ℝ] V :=
  S.V₀ᗮ.subtypeL.comp
    ((ContinuousLinearEquiv.ofBijective S.γPerp S.γPerp_ker S.γPerp_range).symm : B →L[ℝ] _)

theorem γ_rightInv (φ : B) : S.γ (S.rightInv φ) = φ := by
  have := (ContinuousLinearEquiv.ofBijective S.γPerp S.γPerp_ker S.γPerp_range).apply_symm_apply φ
  exact this

/-! #### Harmonic extension, Poisson and DtN operators -/

/-- The `a`-harmonic extension `E φ = Sφ − J₀ Q₀⁻¹ J₀* Q S φ`. -/
def ext : B →L[ℝ] V :=
  S.rightInv - S.J₀.comp ((S.Q₀.symm : S.V₀ →L[ℝ] S.V₀).comp
    ((adjoint S.J₀).comp ((S.Q : V →L[ℝ] V).comp S.rightInv)))

theorem J₀_mem (w : S.V₀) : S.J₀ w ∈ S.V₀ := w.2

theorem γ_J₀ (w : S.V₀) : S.γ (S.J₀ w) = 0 := w.2

theorem γ_ext (φ : B) : S.γ (S.ext φ) = φ := by
  simp [ext, map_sub, S.γ_rightInv, S.γ_J₀]

/-- `E φ` is `a`-harmonic: `a(E φ, v) = 0` for `v ∈ V₀`. -/
theorem ext_harmonic (φ : B) {v : V} (hv : v ∈ S.V₀) : S.a (S.ext φ) v = 0 := by
  have h1 : S.a (S.J₀ (S.Q₀.symm (adjoint S.J₀ (S.Q (S.rightInv φ))))) v =
      S.a (S.rightInv φ) v := by
    have := S.inner_Q₀ (S.Q₀.symm (adjoint S.J₀ (S.Q (S.rightInv φ)))) ⟨v, hv⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left, S.inner_Q] at this
    exact this.symm
  simp only [ext, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_sub]
  rw [h1, sub_self]

theorem ext_harmonic' (φ : B) {v : V} (hv : v ∈ S.V₀) : S.a v (S.ext φ) = 0 := by
  rw [S.symm]; exact S.ext_harmonic φ hv

/-- Uniqueness of the harmonic extension: a harmonic `u` is `E (γ u)`. -/
theorem eq_ext_of_harmonic {u : V} (hu : ∀ v ∈ S.V₀, S.a u v = 0) : u = S.ext (S.γ u) := by
  have hd : u - S.ext (S.γ u) ∈ S.V₀ := by
    rw [S.mem_V₀, map_sub, S.γ_ext, sub_self]
  refine sub_eq_zero.1 (S.eq_zero_of_a_self ?_)
  rw [map_sub S.a, ContinuousLinearMap.sub_apply, hu _ hd, S.ext_harmonic _ hd, sub_self]

/-- The Poisson operator `P = ι E`. -/
def poisson : B →L[ℝ] H := S.ι.comp S.ext

/-- The Dirichlet-to-Neumann operator `R = E* Q E`: `⟪R φ, ψ⟫ = a(E φ, E ψ)`. -/
def dtn : B →L[ℝ] B := (adjoint S.ext).comp ((S.Q : V →L[ℝ] V).comp S.ext)

theorem inner_dtn (φ ψ : B) : ⟪S.dtn φ, ψ⟫_ℝ = S.a (S.ext φ) (S.ext ψ) := by
  simp [dtn, adjoint_inner_left, S.inner_Q]

/-- The DtN form `(φ, ψ) ↦ ⟪R φ, ψ⟫` as a bilinear map. -/
def dtnForm : B →L[ℝ] B →L[ℝ] ℝ := (innerSL ℝ).comp S.dtn

theorem dtnForm_apply (φ ψ : B) : S.dtnForm φ ψ = ⟪S.dtn φ, ψ⟫_ℝ := rfl

theorem dtn_lower_bound : ∃ C, 0 < C ∧ ∀ φ, C * ‖φ‖ ^ 2 ≤ ⟪S.dtn φ, φ⟫_ℝ := by
  obtain ⟨C, hC, hb⟩ := S.coercive_bound
  refine ⟨C / (‖S.γ‖ ^ 2 + 1), by positivity, fun φ => ?_⟩
  rw [S.inner_dtn]
  have h1 : ‖φ‖ ≤ ‖S.γ‖ * ‖S.ext φ‖ := by
    have := S.γ.le_opNorm (S.ext φ)
    rwa [S.γ_ext] at this
  have h2 : ‖φ‖ ^ 2 ≤ (‖S.γ‖ ^ 2 + 1) * ‖S.ext φ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg φ) h1 2
    nlinarith [sq_nonneg ‖S.ext φ‖]
  have hpos : 0 < ‖S.γ‖ ^ 2 + 1 := by positivity
  calc C / (‖S.γ‖ ^ 2 + 1) * ‖φ‖ ^ 2 ≤ C / (‖S.γ‖ ^ 2 + 1) * ((‖S.γ‖ ^ 2 + 1) * ‖S.ext φ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ‖S.ext φ‖ ^ 2 := by field_simp
    _ ≤ _ := hb _

theorem dtn_coercive : IsCoercive S.dtnForm := by
  obtain ⟨C, hC, h⟩ := S.dtn_lower_bound
  exact ⟨C, hC, fun φ => by simpa [dtnForm_apply, sq, mul_assoc] using h φ⟩

/-- The DtN operator as an isomorphism. -/
def dtnEquiv : B ≃L[ℝ] B := S.dtn_coercive.continuousLinearEquivOfBilin

theorem dtnEquiv_apply (φ : B) : S.dtnEquiv φ = S.dtn φ := by
  refine ext_inner_right ℝ fun ψ => ?_
  rw [dtnEquiv, S.dtn_coercive.continuousLinearEquivOfBilin_apply, dtnForm_apply]

/-- `R⁻¹`. -/
def dtnInv : B →L[ℝ] B := (S.dtnEquiv.symm : B →L[ℝ] B)

theorem dtn_dtnInv (φ : B) : S.dtn (S.dtnInv φ) = φ := by
  rw [← S.dtnEquiv_apply]; exact S.dtnEquiv.apply_symm_apply φ

theorem dtnInv_dtn (φ : B) : S.dtnInv (S.dtn φ) = φ := by
  rw [← S.dtnEquiv_apply]; exact S.dtnEquiv.symm_apply_apply φ

/-- `R⁻¹` is bounded below: `⟪g, R⁻¹ g⟫ ≥ c ‖g‖²`. -/
theorem dtnInv_lower_bound : ∃ c, 0 < c ∧ ∀ g, c * ‖g‖ ^ 2 ≤ ⟪g, S.dtnInv g⟫_ℝ := by
  obtain ⟨C, hC, hb⟩ := S.dtn_lower_bound
  refine ⟨C / (‖S.dtn‖ ^ 2 + 1), by positivity, fun g => ?_⟩
  set h := S.dtnInv g
  have hg : g = S.dtn h := (S.dtn_dtnInv g).symm
  have h1 : ‖g‖ ^ 2 ≤ (‖S.dtn‖ ^ 2 + 1) * ‖h‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg g) (hg ▸ S.dtn.le_opNorm h) 2
    rw [mul_pow] at this
    nlinarith [sq_nonneg ‖h‖]
  have hpos : 0 < ‖S.dtn‖ ^ 2 + 1 := by positivity
  calc C / (‖S.dtn‖ ^ 2 + 1) * ‖g‖ ^ 2 ≤ C / (‖S.dtn‖ ^ 2 + 1) * ((‖S.dtn‖ ^ 2 + 1) * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * ‖h‖ ^ 2 := by field_simp
    _ ≤ ⟪S.dtn h, h⟫_ℝ := hb h
    _ = ⟪g, S.dtnInv g⟫_ℝ := by rw [← hg]

/-! #### The Krein formula -/

/-- **Krein resolvent formula**: `G − G_D = P R⁻¹ P*`. -/
theorem krein :
    S.resolvent - S.dirichletResolvent = S.poisson.comp (S.dtnInv.comp (adjoint S.poisson)) := by
  ext f
  set u := S.sol f
  set uD : V := S.J₀ (S.solD f)
  have huD : uD ∈ S.V₀ := (S.solD f).2
  have hG : S.resolvent f = S.ι u := S.resolvent_spec f (S.a_sol f)
  have hGD : S.dirichletResolvent f = S.ι uD := S.dirichletResolvent_spec f (S.a_solD f)
  -- `w = u − u_D` is harmonic, hence `w = E (γ u)`
  have hw : ∀ v ∈ S.V₀, S.a (u - uD) v = 0 := fun v hv => by
    rw [map_sub S.a, ContinuousLinearMap.sub_apply, S.a_sol]
    have := S.a_solD f ⟨v, hv⟩
    simp only at this
    rw [show S.a uD v = ⟪f, S.ι v⟫_ℝ from this, sub_self]
  have hγ : S.γ (u - uD) = S.γ u := by rw [map_sub, show S.γ uD = 0 from huD, sub_zero]
  have hwE : u - uD = S.ext (S.γ u) := by
    have := S.eq_ext_of_harmonic hw; rwa [hγ] at this
  -- `R (γ u) = P* f`
  have hR : S.dtn (S.γ u) = adjoint S.poisson f := by
    refine ext_inner_right ℝ fun ψ => ?_
    rw [S.inner_dtn, ← hwE, adjoint_inner_left, map_sub S.a, ContinuousLinearMap.sub_apply,
      S.a_sol, S.ext_harmonic' ψ huD, sub_zero]
    rfl
  have hγu : S.γ u = S.dtnInv (adjoint S.poisson f) := by
    rw [← hR, S.dtnInv_dtn]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, hG, hGD]
  rw [← map_sub, hwE, hγu]
  rfl

/-! #### The trace identity -/

/-- If `P` is Hilbert–Schmidt, `G − G_D` is nuclear. -/
theorem isNuclear_resolvent_sub (hP : IsHilbertSchmidt S.poisson) :
    IsNuclear (S.resolvent - S.dirichletResolvent) := by
  rw [S.krein]
  exact hP.isNuclear_comp (hP.adjoint.comp_left _)

/-- If `P` is Hilbert–Schmidt, `R′ = P* P` is nuclear. -/
theorem isNuclear_adjoint_poisson_comp (hP : IsHilbertSchmidt S.poisson) :
    IsNuclear ((adjoint S.poisson).comp S.poisson) :=
  hP.adjoint.isNuclear_comp hP

/-- **Trace identity**: `Tr(G − G_D) = Tr(R⁻¹ P* P)` when `P` is Hilbert–Schmidt. -/
theorem trace_resolvent_sub (hP : IsHilbertSchmidt S.poisson) :
    trace (S.resolvent - S.dirichletResolvent) =
      trace (S.dtnInv.comp ((adjoint S.poisson).comp S.poisson)) := by
  rw [S.krein, IsHilbertSchmidt.trace_comp_comm hP (hP.adjoint.comp_left _)]
  rfl

/-- If `G − G_D` is trace class, then `P` is Hilbert–Schmidt (positivity of `R⁻¹`). -/
theorem isHilbertSchmidt_poisson_of_isNuclear
    (h : IsNuclear (S.resolvent - S.dirichletResolvent)) : IsHilbertSchmidt S.poisson := by
  obtain ⟨c, hc, hb⟩ := S.dtnInv_lower_bound
  refine (IsHilbertSchmidt.adjoint_iff _).1
    (isHilbertSchmidt_of_le_inner h (adjoint S.poisson) hc fun f => ?_)
  rw [S.krein]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← adjoint_inner_left]
  exact hb _

/-- **Trace identity**, assuming only that `G − G_D` is trace class. -/
theorem trace_resolvent_sub_of_isNuclear
    (h : IsNuclear (S.resolvent - S.dirichletResolvent)) :
    trace (S.resolvent - S.dirichletResolvent) =
      trace (S.dtnInv.comp ((adjoint S.poisson).comp S.poisson)) :=
  S.trace_resolvent_sub (S.isHilbertSchmidt_poisson_of_isNuclear h)

end FormData

/-! ### The λ-family of a closed nonnegative form -/

/-- A closed nonnegative form realized on its form domain `V`: `q` bounded, symmetric,
nonnegative, with `c ‖u‖² ≤ q(u,u) + ‖ι u‖²` (the form norm controls the `V`-norm), together
with a bounded surjective trace map `γ : V → B`. The self-adjoint operator `A ≥ 0` on `H`
associated with `q` has form-sense resolvent `(A + λ)⁻¹ = (toFormData λ).resolvent`. -/
structure ClosedForm (V B H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The form. -/
  q : V →L[ℝ] V →L[ℝ] ℝ
  symm : ∀ u v, q u v = q v u
  nonneg : ∀ u, 0 ≤ q u u
  /-- The embedding of the form domain into the ambient Hilbert space. -/
  ι : V →L[ℝ] H
  closed : ∃ c, 0 < c ∧ ∀ u, c * ‖u‖ ^ 2 ≤ q u u + ‖ι u‖ ^ 2
  /-- The trace map. -/
  γ : V →L[ℝ] B
  surj : Function.Surjective γ

namespace ClosedForm

variable (F : ClosedForm V B H)

/-- `(u, v) ↦ ⟪ι u, ι v⟫`. -/
def ambientForm : V →L[ℝ] V →L[ℝ] ℝ := (innerSL ℝ).bilinearComp F.ι F.ι

/-- `q_λ = q + λ ⟪ι ·, ι ·⟫`. -/
def qt (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := F.q + t • F.ambientForm

theorem qt_apply (t : ℝ) (u v : V) : F.qt t u v = F.q u v + t * ⟪F.ι u, F.ι v⟫_ℝ := by
  simp [qt, ambientForm]

theorem qt_sub_qt (t s : ℝ) (u v : V) :
    F.qt t u v = F.qt s u v + (t - s) * ⟪F.ι u, F.ι v⟫_ℝ := by
  rw [F.qt_apply, F.qt_apply]; ring

/-- The closedness constant. -/
def cst : ℝ := Classical.choose F.closed

theorem cst_pos : 0 < F.cst := (Classical.choose_spec F.closed).1

theorem closed_bound (u : V) : F.cst * ‖u‖ ^ 2 ≤ F.q u u + ‖F.ι u‖ ^ 2 :=
  (Classical.choose_spec F.closed).2 u

theorem qt_lower {t : ℝ} (ht : 0 < t) (u : V) : min 1 t * F.cst * ‖u‖ ^ 2 ≤ F.qt t u u := by
  rw [F.qt_apply, real_inner_self_eq_norm_sq]
  have hm1 : min 1 t ≤ 1 := min_le_left _ _
  have hmt : min 1 t ≤ t := min_le_right _ _
  have hm0 : 0 < min 1 t := lt_min one_pos ht
  have hq := F.nonneg u
  have hb := F.closed_bound u
  have hι := sq_nonneg ‖F.ι u‖
  calc min 1 t * F.cst * ‖u‖ ^ 2 = min 1 t * (F.cst * ‖u‖ ^ 2) := by ring
    _ ≤ min 1 t * (F.q u u + ‖F.ι u‖ ^ 2) := mul_le_mul_of_nonneg_left hb hm0.le
    _ ≤ F.q u u + t * ‖F.ι u‖ ^ 2 := by nlinarith

theorem qt_coercive {t : ℝ} (ht : 0 < t) : IsCoercive (F.qt t) :=
  ⟨min 1 t * F.cst, mul_pos (lt_min one_pos ht) F.cst_pos, fun u => by
    simpa [sq, mul_assoc] using F.qt_lower ht u⟩

/-- The Krein data of `q_λ`, `λ > 0`. -/
def toFormData (t : ℝ) (ht : 0 < t) : FormData V B H where
  a := F.qt t
  coercive := F.qt_coercive ht
  symm u v := by rw [F.qt_apply, F.qt_apply, F.symm, real_inner_comm]
  γ := F.γ
  surj := F.surj
  ι := F.ι

/-- The harmonic-extension family (`0` for `λ ≤ 0`). -/
def E (t : ℝ) : B →L[ℝ] V := if h : 0 < t then (F.toFormData t h).ext else 0

/-- The Poisson family `P(λ)`. -/
def P (t : ℝ) : B →L[ℝ] H := if h : 0 < t then (F.toFormData t h).poisson else 0

/-- The DtN family `R(λ)`. -/
def R (t : ℝ) : B →L[ℝ] B := if h : 0 < t then (F.toFormData t h).dtn else 0

theorem E_of_pos {t : ℝ} (ht : 0 < t) : F.E t = (F.toFormData t ht).ext := dif_pos ht
theorem P_of_pos {t : ℝ} (ht : 0 < t) : F.P t = (F.toFormData t ht).poisson := dif_pos ht
theorem R_of_pos {t : ℝ} (ht : 0 < t) : F.R t = (F.toFormData t ht).dtn := dif_pos ht

theorem P_eq {t : ℝ} (ht : 0 < t) : F.P t = F.ι.comp (F.E t) := by
  rw [F.P_of_pos ht, F.E_of_pos ht]; rfl

theorem γ_E {t : ℝ} (ht : 0 < t) (φ : B) : F.γ (F.E t φ) = φ := by
  rw [F.E_of_pos ht]; exact (F.toFormData t ht).γ_ext φ

theorem E_harmonic {t : ℝ} (ht : 0 < t) (φ : B) {v : V} (hv : F.γ v = 0) :
    F.qt t (F.E t φ) v = 0 := by
  rw [F.E_of_pos ht]; exact (F.toFormData t ht).ext_harmonic φ hv

theorem E_harmonic' {t : ℝ} (ht : 0 < t) (φ : B) {v : V} (hv : F.γ v = 0) :
    F.qt t v (F.E t φ) = 0 := by
  rw [F.E_of_pos ht]; exact (F.toFormData t ht).ext_harmonic' φ hv

theorem inner_R {t : ℝ} (ht : 0 < t) (φ ψ : B) :
    ⟪F.R t φ, ψ⟫_ℝ = F.qt t (F.E t φ) (F.E t ψ) := by
  rw [F.R_of_pos ht, F.E_of_pos ht]; exact (F.toFormData t ht).inner_dtn φ ψ

theorem γ_E_sub {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (φ : B) :
    F.γ (F.E t φ - F.E s φ) = 0 := by
  rw [map_sub, F.γ_E ht, F.γ_E hs, sub_self]

/-- **Exact variation of the DtN operator**: `R(μ) − R(λ) = (μ − λ) P(λ)* P(μ)`. -/
theorem dtn_sub {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    F.R t - F.R s = (t - s) • ((adjoint (F.P s)).comp (F.P t)) := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, F.inner_R ht, F.inner_R hs,
    ContinuousLinearMap.smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
    adjoint_inner_left, F.P_eq ht, F.P_eq hs]
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : F.qt t (F.E t φ) (F.E t ψ) = F.qt t (F.E t φ) (F.E s ψ) := by
    have := F.E_harmonic ht φ (F.γ_E_sub ht hs ψ)
    rw [map_sub] at this
    linarith
  have h3 : F.qt s (F.E t φ) (F.E s ψ) = F.qt s (F.E s φ) (F.E s ψ) := by
    have := F.E_harmonic' hs ψ (F.γ_E_sub ht hs φ)
    rw [map_sub (F.qt s), ContinuousLinearMap.sub_apply] at this
    linarith
  rw [h1, F.qt_sub_qt t s, h3]
  ring

/-- Lipschitz dependence of the harmonic extension on `λ`. -/
theorem norm_E_sub_le {t s : ℝ} (hs : 0 < s) (hts : s / 2 < t) :
    ‖F.E t - F.E s‖ ≤
      |t - s| * (‖F.ι‖ ^ 2 * ‖F.E s‖ / (min 1 (s / 2) * F.cst)) := by
  have ht : 0 < t := lt_trans (half_pos hs) hts
  have hc' : 0 < min 1 (s / 2) * F.cst := mul_pos (lt_min one_pos (half_pos hs)) F.cst_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  set d := F.E t φ - F.E s φ with hd
  have hγd : F.γ d = 0 := F.γ_E_sub ht hs φ
  -- `q_μ(d, d) = −(μ − λ) ⟪ι E_λ φ, ι d⟫`
  have hqdd : F.qt t d d = -((t - s) * ⟪F.ι (F.E s φ), F.ι d⟫_ℝ) := by
    have e1 : F.qt t d d = F.qt t (F.E t φ) d - F.qt t (F.E s φ) d := by
      rw [hd, map_sub (F.qt t), ContinuousLinearMap.sub_apply]
    rw [e1, F.E_harmonic ht φ hγd, F.qt_sub_qt t s, F.E_harmonic hs φ hγd]
    ring
  have hlow : min 1 (s / 2) * F.cst * ‖d‖ ^ 2 ≤ F.qt t d d := by
    refine le_trans ?_ (F.qt_lower ht d)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ F.cst_pos.le)
      (sq_nonneg _)
    exact min_le_min le_rfl hts.le
  have hup : F.qt t d d ≤ |t - s| * (‖F.ι‖ ^ 2 * ‖F.E s‖ * ‖φ‖) * ‖d‖ := by
    rw [hqdd]
    have hi : |⟪F.ι (F.E s φ), F.ι d⟫_ℝ| ≤ ‖F.ι‖ ^ 2 * ‖F.E s‖ * ‖φ‖ * ‖d‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have a1 := F.ι.le_opNorm (F.E s φ)
      have a2 := F.ι.le_opNorm d
      have a3 := (F.E s).le_opNorm φ
      calc ‖F.ι (F.E s φ)‖ * ‖F.ι d‖ ≤ (‖F.ι‖ * (‖F.E s‖ * ‖φ‖)) * (‖F.ι‖ * ‖d‖) := by
            refine mul_le_mul (a1.trans (mul_le_mul_of_nonneg_left a3 (norm_nonneg _))) a2
              (norm_nonneg _) (by positivity)
        _ = _ := by ring
    calc -((t - s) * ⟪F.ι (F.E s φ), F.ι d⟫_ℝ) ≤ |t - s| * |⟪F.ι (F.E s φ), F.ι d⟫_ℝ| := by
          rw [← abs_mul]; exact neg_le_abs _
      _ ≤ |t - s| * (‖F.ι‖ ^ 2 * ‖F.E s‖ * ‖φ‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ = _ := by ring
  have key : min 1 (s / 2) * F.cst * ‖d‖ ≤ |t - s| * (‖F.ι‖ ^ 2 * ‖F.E s‖ * ‖φ‖) := by
    rcases (norm_nonneg d).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have := hlow.trans hup
      rw [sq, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this hpos
  rw [ContinuousLinearMap.sub_apply]
  rw [← hd]
  calc ‖d‖ = (min 1 (s / 2) * F.cst * ‖d‖) / (min 1 (s / 2) * F.cst) :=
        (mul_div_cancel_left₀ _ hc'.ne').symm
    _ ≤ (|t - s| * (‖F.ι‖ ^ 2 * ‖F.E s‖ * ‖φ‖)) / (min 1 (s / 2) * F.cst) :=
        div_le_div_of_nonneg_right key hc'.le
    _ = _ := by ring

/-- Continuity of the Poisson family at `λ > 0` (in operator norm). -/
theorem tendsto_P {s : ℝ} (hs : 0 < s) : Tendsto F.P (𝓝 s) (𝓝 (F.P s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M := ‖F.ι‖ ^ 2 * ‖F.E s‖ / (min 1 (s / 2) * F.cst)
  have hev : ∀ᶠ t in 𝓝 s, s / 2 < t := Ioi_mem_nhds (half_lt_self hs)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun t => ‖F.ι‖ * (|t - s| * M)) ?_
  · filter_upwards [hev] with t hts
    have ht : 0 < t := lt_trans (half_pos hs) hts
    rw [F.P_eq ht, F.P_eq hs, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (F.norm_E_sub_le hs hts) (norm_nonneg _))
  · have : Continuous fun t : ℝ => ‖F.ι‖ * (|t - s| * M) := by fun_prop
    simpa using this.tendsto s

/-- **`dR/dλ = P* P`** (in operator norm). -/
theorem hasDerivAt_R {s : ℝ} (hs : 0 < s) :
    HasDerivAt F.R ((adjoint (F.P s)).comp (F.P s)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous fun T : B →L[ℝ] H => (adjoint (F.P s)).comp T :=
    (compL ℝ B H B (adjoint (F.P s))).continuous
  have hlim : Tendsto (fun t => (adjoint (F.P s)).comp (F.P t)) (𝓝[≠] s)
      (𝓝 ((adjoint (F.P s)).comp (F.P s))) :=
    (hc.tendsto _).comp ((F.tendsto_P hs).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  have hpos : ∀ᶠ t in 𝓝[≠] s, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs)
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht hne
  rw [slope_def_module, F.dtn_sub ht hs, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]

theorem deriv_R {s : ℝ} (hs : 0 < s) : deriv F.R s = (adjoint (F.P s)).comp (F.P s) :=
  (F.hasDerivAt_R hs).deriv

/-- **Krein formula** for `q_λ`: `(A+λ)⁻¹ − (A_D+λ)⁻¹ = P(λ) R(λ)⁻¹ P(λ)*`. -/
theorem krein {t : ℝ} (ht : 0 < t) :
    (F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent =
      F.P t ∘L ((F.toFormData t ht).dtnInv ∘L adjoint (F.P t)) := by
  rw [F.P_of_pos ht]; exact (F.toFormData t ht).krein

/-- `R(λ)⁻¹` inverts `R(λ)`. -/
theorem R_dtnInv {t : ℝ} (ht : 0 < t) (φ : B) : F.R t ((F.toFormData t ht).dtnInv φ) = φ := by
  rw [F.R_of_pos ht]; exact (F.toFormData t ht).dtn_dtnInv φ

/-- **Trace identity** `Tr((A+λ)⁻¹ − (A_D+λ)⁻¹) = Tr(R(λ)⁻¹ R′(λ))`, for `P(λ)` Hilbert–Schmidt;
both sides are then nuclear. -/
theorem trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs {t : ℝ} (ht : 0 < t)
    (hP : IsHilbertSchmidt (F.P t)) :
    IsNuclear ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) ∧
    IsNuclear (deriv F.R t) ∧
    trace ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) =
      trace ((F.toFormData t ht).dtnInv ∘L deriv F.R t) := by
  rw [F.P_of_pos ht] at hP
  rw [F.deriv_R ht, F.P_of_pos ht]
  exact ⟨(F.toFormData t ht).isNuclear_resolvent_sub hP,
    (F.toFormData t ht).isNuclear_adjoint_poisson_comp hP,
    (F.toFormData t ht).trace_resolvent_sub hP⟩

/-- **Trace identity** `Tr((A+λ)⁻¹ − (A_D+λ)⁻¹) = Tr(R(λ)⁻¹ R′(λ))`, assuming only that the
resolvent difference is trace class. -/
theorem trace_resolvent_sub_eq_trace_dtnInv_deriv {t : ℝ} (ht : 0 < t)
    (h : IsNuclear ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent)) :
    trace ((F.toFormData t ht).resolvent - (F.toFormData t ht).dirichletResolvent) =
      trace ((F.toFormData t ht).dtnInv ∘L deriv F.R t) := by
  rw [F.deriv_R ht, F.P_of_pos ht]
  exact (F.toFormData t ht).trace_resolvent_sub_of_isNuclear h

end ClosedForm

end ArithCoh.Jorgenson.Gluing.Krein
