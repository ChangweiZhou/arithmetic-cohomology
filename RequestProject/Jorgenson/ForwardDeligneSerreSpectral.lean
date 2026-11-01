module

public import RequestProject.Jorgenson.ForwardDeligneQuillenSpectralCore
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Deligne Lemma 1.3, spectral part: `det'(∂̄*_{V'}∂̄_{V'}) = det'(∂̄*_V ∂̄_V)`

Serre duality at the level of the `∂̄`-complexes (Deligne: "Serre duality is induced by the
duality `(1/2πi)∫ α∧β` between the `∂̄`-complexes for `V` and `V'`"), combined with the
metrics, is a pair of conjugate-linear bijections (the Hodge-star / metric conjugations)

* `J₀ : Ω^{0,1}(V) → Ω^{0,0}(V')`,  `J₁ : Ω^{0,0}(V) → Ω^{0,1}(V')`

intertwining, up to sign, `∂̄_{V'}` with the formal adjoint `∂̄*_V` and `∂̄*_{V'}` with `∂̄_V`
(`SerreHodgeIntertwining`, stated on graphs, so no closedness or domain conventions are
needed). On X_σ, `J₀` is the branch's metric conjugation `ω ↦ H·conj ω` from
`ComplexFibreComplementaryHolomorphicSections` (its inverse `t ↦ conj t / H` is
`complexFibreComplementaryInverseMetricForm`).

Proved:

* `compEigenspace_map_serre`: `J₀` maps the `μ`-eigenspace of `∂̄_V∂̄*_V` (on `Ω^{0,1}(V)`) onto
  the `μ`-eigenspace of `∂̄*_{V'}∂̄_{V'}` (on `Ω^{0,0}(V')`), for every real `μ`.
* `finrank_compEigenspace_serre`: hence, for real `μ ≠ 0`, the multiplicity of `μ` in
  `∂̄*_{V'}∂̄_{V'}` equals its multiplicity in `∂̄*_V∂̄_V` (spectral core
  `finrank_compEigenspace_eq`; the conjugate-linear transport preserves complex dimension,
  `finrank_eq_of_conjLinearEquiv`).
* `zetaDet_serre`: therefore any eigenvalue families listing these spectra with multiplicity
  have the same Dirichlet series, and any analytic continuations have the same
  `det' = exp(−ζ'(0))`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate Topology

namespace ArithCoh.Jorgenson.DeligneSerre

open ArithCoh.Jorgenson.DeligneQuillen

/-- A conjugate-linear isomorphism preserves complex dimension (compare real dimensions). -/
theorem finrank_eq_of_conjLinearEquiv {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (J : A ≃ₗ⋆[ℂ] B) :
    Module.finrank ℂ A = Module.finrank ℂ B := by
  let Jr : A ≃ₗ[ℝ] B :=
    { toFun := J
      invFun := J.symm
      map_add' := J.map_add
      map_smul' := fun r x => by
        change J ((r : ℂ) • x) = (r : ℂ) • J x
        rw [J.map_smulₛₗ, Complex.conj_ofReal]
      left_inv := J.symm_apply_apply
      right_inv := J.apply_symm_apply }
  have h := Jr.finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at h
  omega

section Graph

variable {R E F : Type*} [Field R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

theorem mem_compEigenspace_iff_graph {T : E →ₗ.[R] F} {S : F →ₗ.[R] E} {μ : R} {x : E} :
    x ∈ compEigenspace T S μ ↔ ∃ y, (x, y) ∈ T.graph ∧ (y, μ • x) ∈ S.graph := by
  constructor
  · rintro ⟨⟨x', y⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨y, h1, h2⟩
  · rintro ⟨y, h1, h2⟩
    exact ⟨(x, y), ⟨h1, h2⟩, rfl⟩

end Graph

variable {E0 E1 F0 F1 : Type*}
  [AddCommGroup E0] [Module ℂ E0] [AddCommGroup E1] [Module ℂ E1]
  [AddCommGroup F0] [Module ℂ F0] [AddCommGroup F1] [Module ℂ F1]

/-- Serre/Hodge intertwining of the two `∂̄`-complexes, on graphs:
`∂̄_{V'} ∘ J₀ = −J₁ ∘ ∂̄*_V` and `∂̄*_{V'} ∘ J₁ = −J₀ ∘ ∂̄_V`, domains included. -/
structure SerreHodgeIntertwining (T : E0 →ₗ.[ℂ] E1) (S : E1 →ₗ.[ℂ] E0)
    (T' : F0 →ₗ.[ℂ] F1) (S' : F1 →ₗ.[ℂ] F0) (J0 : E1 ≃ₗ⋆[ℂ] F0) (J1 : E0 ≃ₗ⋆[ℂ] F1) :
    Prop where
  dbar' : ∀ y x, (y, x) ∈ S.graph ↔ (J0 y, -J1 x) ∈ T'.graph
  dbarStar' : ∀ x y, (x, y) ∈ T.graph ↔ (J1 x, -J0 y) ∈ S'.graph

variable {T : E0 →ₗ.[ℂ] E1} {S : E1 →ₗ.[ℂ] E0} {T' : F0 →ₗ.[ℂ] F1} {S' : F1 →ₗ.[ℂ] F0}
  {J0 : E1 ≃ₗ⋆[ℂ] F0} {J1 : E0 ≃ₗ⋆[ℂ] F1}

/-- `J₀` carries the `μ`-eigenspace of `∂̄∂̄*` (on `(0,1)`-forms of `V`) onto the
`μ`-eigenspace of `∂̄'*∂̄'` (on sections of `V'`), `μ` real. -/
theorem compEigenspace_map_serre (h : SerreHodgeIntertwining T S T' S' J0 J1) (μ : ℝ) :
    (compEigenspace S T (μ : ℂ)).map (J0 : E1 →ₛₗ[starRingEnd ℂ] F0) =
      compEigenspace T' S' (μ : ℂ) := by
  have hJ0μ : ∀ y, J0 ((μ : ℂ) • y) = (μ : ℂ) • J0 y := fun y => by
    rw [J0.map_smulₛₗ, Complex.conj_ofReal]
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, h1, h2⟩ := mem_compEigenspace_iff_graph.mp hy
    refine mem_compEigenspace_iff_graph.mpr ⟨-J1 x, (h.dbar' y x).mp h1, ?_⟩
    have h3 := (h.dbarStar' x ((μ : ℂ) • y)).mp h2
    have h4 := S'.graph.neg_mem h3
    rw [Prod.neg_mk, neg_neg, hJ0μ] at h4
    exact h4
  · intro hz
    obtain ⟨w, h1, h2⟩ := mem_compEigenspace_iff_graph.mp hz
    refine ⟨J0.symm z, ?_, J0.apply_symm_apply z⟩
    set y := J0.symm z
    set x := -J1.symm w
    have hw : w = -J1 x := by simp [x]
    have hz' : z = J0 y := (J0.apply_symm_apply z).symm
    refine mem_compEigenspace_iff_graph.mpr ⟨x, ?_, ?_⟩
    · rw [h.dbar' y x, ← hz', ← hw]; exact h1
    · have h3 : (J1 (-x), -J0 (-((μ : ℂ) • y))) ∈ S'.graph := by
        have : J1 (-x) = w := by rw [map_neg, ← hw]
        rw [this, map_neg, neg_neg, hJ0μ, ← hz']
        exact h2
      have h4 := (h.dbarStar' (-x) (-((μ : ℂ) • y))).mpr h3
      have h5 := T.graph.neg_mem h4
      rw [Prod.neg_mk, neg_neg, neg_neg] at h5
      exact h5

/-- **Multiplicities agree.** For real `μ ≠ 0`, `μ` has the same multiplicity in
`∂̄*_{V'}∂̄_{V'}` and in `∂̄*_V ∂̄_V`. -/
theorem finrank_compEigenspace_serre (h : SerreHodgeIntertwining T S T' S' J0 J1) (μ : ℝ)
    (hμ : μ ≠ 0) :
    Module.finrank ℂ (compEigenspace T' S' (μ : ℂ)) =
      Module.finrank ℂ (compEigenspace T S (μ : ℂ)) := by
  rw [finrank_compEigenspace_eq T S (μ : ℂ) (Complex.ofReal_ne_zero.mpr hμ)]
  rw [← compEigenspace_map_serre h μ]
  exact (finrank_eq_of_conjLinearEquiv (J0.submoduleMap (compEigenspace S T (μ : ℂ)))).symm

/-- **Deligne, Lemma 1.3, `det'` part.** Let `λ` and `λ'` list the nonzero eigenvalues of
`∂̄*_V ∂̄_V` and `∂̄*_{V'}∂̄_{V'}` with multiplicity (fibre cardinalities = eigenspace
dimensions). Then their Dirichlet series agree, and so do the regularized determinants of any
continuations `ζ, ζ'` analytic on a preconnected open set `U ∋ 0` reaching `Re s > 1`. -/
theorem zetaDet_serre (h : SerreHodgeIntertwining T S T' S' J0 J1)
    {ι κ : Type*} (lam : ι → ℝ) (lam' : κ → ℝ)
    [∀ r, Finite {i // lam i = r}] [∀ r, Finite {j // lam' j = r}]
    (hlam0 : ∀ i, lam i ≠ 0) (hlam0' : ∀ j, lam' j ≠ 0)
    (hlam : ∀ r : ℝ, r ≠ 0 → Nat.card {i // lam i = r} =
      Module.finrank ℂ (compEigenspace T S (r : ℂ)))
    (hlam' : ∀ r : ℝ, r ≠ 0 → Nat.card {j // lam' j = r} =
      Module.finrank ℂ (compEigenspace T' S' (r : ℂ)))
    {ζ ζ' : ℂ → ℂ} {U : Set ℂ} (hζ : AnalyticOnNhd ℂ ζ U) (hζ' : AnalyticOnNhd ℂ ζ' U)
    (hU : IsPreconnected U) (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hre : 1 < z₀.re)
    (hD : ∀ s ∈ U, 1 < s.re → ζ s = ∑' i, ((lam i : ℂ) ^ (-s)))
    (hD' : ∀ s ∈ U, 1 < s.re → ζ' s = ∑' j, ((lam' j : ℂ) ^ (-s))) :
    zetaDet ζ' = zetaDet ζ := by
  have hcard : ∀ r, Nat.card {j // lam' j = r} = Nat.card {i // lam i = r} := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have e1 : IsEmpty {i // lam i = 0} := ⟨fun i => hlam0 i.1 i.2⟩
      have e2 : IsEmpty {j // lam' j = 0} := ⟨fun j => hlam0' j.1 j.2⟩
      simp
    · rw [hlam r hr, hlam' r hr, finrank_compEigenspace_serre h r hr]
  refine zetaDet_eq_of_dirichlet hζ' hζ hU hUo h0 hz₀ hre (D := fun s => ∑' i, ((lam i : ℂ) ^ (-s)))
    ?_ hD
  intro s hs hres
  rw [hD' s hs hres]
  exact dirichlet_eq_of_fiber_card lam' lam hcard s

end ArithCoh.Jorgenson.DeligneSerre
