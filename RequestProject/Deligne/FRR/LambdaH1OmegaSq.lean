import RequestProject.Deligne.A06T3Reduction
import RequestProject.Deligne.FRR.LambdaDetAlgebra
/-! # § Lambda (worker wF3), part D: `H¹(X, ω^{⊗2}) = 0` and `λ(RΓ(2ω̂)) = det H⁰(ω^{⊗2})`

**`RelativeDualityTrace C` does not give `H¹(X, ω^{⊗2}) = 0`.** It is a statement about the two
modules `H¹(X, 𝒪)` and `H¹(X, ω)` only (torsion-freeness and a surjective trace in degree one, untwisted).
`H¹(X, ω^{⊗2})` is dual to `H⁰(X, ω^{-1})` only by *twisted* duality
`Rf_*(ω ⊗ M^∨)[1] ≅ RHom(Rf_*M, 𝓞_K)` with `M = ω^{-1}`, which gives
`0 → Ext¹(H¹(X, ω^{-1})_tors, 𝓞_K) → H¹(X, ω^{⊗2}) → Hom(H⁰(X, ω^{-1}), 𝓞_K) → 0`. Here
`H⁰(X, ω^{-1}) = 0` does follow from `deg ω_K^{-1} < 0` on the generic fibre (`H⁰` is torsion-free),
but the torsion of `H¹(X, ω^{-1})` measures the jumps of `h⁰(X_v, ω_v^{-1})` on the closed fibres. So
the generic negativity is not enough. What is needed is fibrewise vanishing, which uses relative
minimality (`ω` nef on fibre components) and numerical connectedness of the fibres (Zariski's lemma),
together with base change.

**Chosen minimal named classical inputs** (`Prop`s, not proved here):
* `FrrLambdaTopBaseChange C F`: for every closed point `s`, `H¹(X, F)/𝔭_s H¹(X, F) ≅ H¹(X_s, F_s)`
  (top-degree cohomology and base change for proper flat `f` with fibres of dimension `1`;
  EGA III 7.7.10 / Hartshorne III.12.11; stated as an additive isomorphism, which the classical
  `k(s)`-linear one implies);
* `FrrLambdaFibreH1Vanishing C F`: `H¹(X_s, F_s) = 0` at every closed `s`. For `F ≅ ω^{⊗2}`,
  `X` regular relatively minimal of genus `g ≥ 2`: `H¹(X_s, ω_s^{⊗2}) ≅ H⁰(X_s, ω_s^{-1})^∨ = 0`.

Proved here: `frrLambda_subsingleton_of_forall_maximal` (Nakayama over `𝓞_K`),
**`frrLambda_h1_subsingleton`** (`H¹(X, F) = 0` from the two inputs; no generic-fibre input is needed),
and **`frrLambda_omegaSq_lattice`** (FRR's lattice of `λ(RΓ(X, F))` is `𝔡(H⁰)`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K]

/-- Nakayama over `𝓞_K`: a finite module with `M = 𝔭M` at every maximal `𝔭` is zero. -/
theorem frrLambda_subsingleton_of_forall_maximal {M : Type} [AddCommGroup M] [Module (𝓞 K) M]
    [Module.Finite (𝓞 K) M]
    (h : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → Subsingleton (M ⧸ (𝔭 • ⊤ : Submodule (𝓞 K) M))) :
    Subsingleton M := by
  let A : Ideal (𝓞 K) := Module.annihilator (𝓞 K) M
  have hA : A = ⊤ := by
    by_contra hne
    obtain ⟨𝔭, h𝔭, hA𝔭⟩ := Ideal.exists_le_maximal A hne
    have htop : (𝔭 • ⊤ : Submodule (𝓞 K) M) = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (h 𝔭 h𝔭)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔭 ⊤
      (Module.Finite.fg_top) (by rw [htop])
    have hrA : r ∈ A := Module.mem_annihilator.mpr fun m => hr0 m Submodule.mem_top
    have h1 : (1 : 𝓞 K) ∈ 𝔭 := by
      have := 𝔭.sub_mem (hA𝔭 hrA) hr
      simpa using this
    exact h𝔭.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨fun x y => ?_⟩
  have h1 : (1 : 𝓞 K) ∈ A := hA ▸ Submodule.mem_top
  have hx : (1 : 𝓞 K) • x = 0 := Module.mem_annihilator.mp h1 x
  have hy : (1 : 𝓞 K) • y = 0 := Module.mem_annihilator.mp h1 y
  rw [one_smul] at hx hy
  rw [hx, hy]


variable (C : ProjectiveFlatRelativeCurve K) (F : C.X.Modules)

/-- `F|_{X_s}` on the scheme-theoretic fibre (FRR/our `ArithCoh.SerreLambda.fibreLine`, same term). -/
abbrev frrLambdaFibreSheaf (s : Spec (CommRingCat.of (𝓞 K))) : (C.f.fiber s).Modules :=
  (Scheme.Modules.pullback (C.f.fiberι s)).obj F

/-- **Classical input: top cohomology commutes with base change** (fibres of dimension `1`). -/
def FrrLambdaTopBaseChange : Prop :=
  ∀ s : Spec (CommRingCat.of (𝓞 K)), s.asIdeal.IsMaximal →
    Nonempty ((HR (baseHom C.f) F 1 ⧸ (s.asIdeal • ⊤ : Submodule (𝓞 K) (HR (baseHom C.f) F 1))) ≃+
      (modAb (frrLambdaFibreSheaf C F s)).H' 1 ⊤)

/-- **Classical input: fibrewise vanishing** `H¹(X_s, F_s) = 0` at every closed point. -/
def FrrLambdaFibreH1Vanishing : Prop :=
  ∀ s : Spec (CommRingCat.of (𝓞 K)), s.asIdeal.IsMaximal →
    Subsingleton ((modAb (frrLambdaFibreSheaf C F s)).H' 1 ⊤)

theorem frrLambda_h1_subsingleton [Module.Finite (𝓞 K) (HR (baseHom C.f) F 1)]
    (hBC : FrrLambdaTopBaseChange C F) (hV : FrrLambdaFibreH1Vanishing C F) :
    Subsingleton (HR (baseHom C.f) F 1) := by
  refine frrLambda_subsingleton_of_forall_maximal (K := K) fun 𝔭 h𝔭 => ?_
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨𝔭, h𝔭.isPrime⟩
  obtain ⟨φ⟩ := hBC s h𝔭
  haveI := hV s h𝔭
  exact φ.toEquiv.subsingleton


theorem frrLambda_h1_subsingleton_of_rankOne (hF : LocallyRankOne F)
    (hBC : FrrLambdaTopBaseChange C F) (hV : FrrLambdaFibreH1Vanishing C F) :
    Subsingleton (HR (baseHom C.f) F 1) :=
  haveI := ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C F
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne F hF) 1
  frrLambda_h1_subsingleton C F hBC hV

theorem frrLambda_omegaSq_lattice (hF : LocallyRankOne F)
    (hBC : FrrLambdaTopBaseChange C F) (hV : FrrLambdaFibreH1Vanishing C F)
    [Module.Finite (𝓞 K) (HR (baseHom C.f) F 0)] [Module.Finite (𝓞 K) (HR (baseHom C.f) F 1)]
    [Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) F 0)] {n0 n1 : ℕ}
    (c0 : Module.Basis (Fin n0) K (K ⊗[𝓞 K] HR (baseHom C.f) F 0))
    (c1 : Module.Basis (Fin n1) K (K ⊗[𝓞 K] HR (baseHom C.f) F 1)) (t0 t1 : Ideal (𝓞 K))
    (ht0 : Ideal.absNorm t0 = Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) F 0)))
    (ht1 : Ideal.absNorm t1 = Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) F 1))) :
    ((frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c0).lattice :
          FractionalIdeal (𝓞 K)⁰ K) *
        ((frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c1).lattice)⁻¹ :
          (FractionalIdeal (𝓞 K)⁰ K)ˣ)) *
      (t1 : FractionalIdeal (𝓞 K)⁰ K) * (t0 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ =
    (frrLambdaFrac (ArithCoh.SerreLambda.IntegralDeterminantData.ofBasis (𝓞 K) K _ c0).lattice :
        FractionalIdeal (𝓞 K)⁰ K) :=
  haveI := frrLambda_h1_subsingleton_of_rankOne C F hF hBC hV
  frrLambda_lattice_of_h1Subsingleton c0 c1 t0 t1 ht0 ht1
end ArithCoh.Deligne.FRR
