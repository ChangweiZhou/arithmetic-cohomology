import GateACuspRootSymmetry
import FormalSchemes.AdicMorphism
import FormalSchemes.SpfFunctorial

/-!
# Gate A3(b): the affine FORMAL root chart `Spf A[t]/(t^N - θ) → Spf A`

For an adic ring `A` (ideal of definition `I`, `I`-adically complete) and any
`θ ∈ A` (no unit assumption: `θ` may vanish on the cusp divisor), the root algebra
`R = A[t]/(t^N - θ)` (`RootAlg θ N`, `N > 0`) is

* `I`-adically complete as an `A`-module (`rootAlg_isAdicComplete`): it is finite free with basis
  `1, t, …, t^{N-1}`, and finite free modules over a complete ring are complete
  (`isAdicComplete_of_basis`; no Noetherian hypothesis);
* an adic ring for the extended ideal `I·R` and its adic topology (`rootAlg_isAdicRing`), and
  Noetherian when `A` is (`rootAlg_isNoetherianRing`).

Hence the affine formal scheme `formalRootChart I θ N = Spf R` exists, with the structure
morphism `formalRootChartMap : Spf R ⟶ Spf A` induced by the adic homomorphism `A → R`.
This is the formal (not schematic) affine chart of the root cover; it is the correct local
object over the formal nodes of the root chain, whose parameter is topologically nilpotent.

Functoriality used by the gluing (all at the level of locally ringed spaces):
* `baseLift_isAdicHom`: a base map `σ : A → A'` which is adic (`I·A' = I'`) and satisfies
  `σ θ = v^N θ'` lifts to an ADIC map of root algebras `t ↦ v t'` (`baseLift`);
* `formalBaseLift_over`: the induced morphism of formal root charts lies over the morphism
  `Spf A' ⟶ Spf A` of the base (the chart-change square commutes);
* `formalBaseLift_comp`, `formalBaseLift_id`: lifts compose (the cocycle law of chart changes is
  inherited from `baseLift_comp`);
* `isIso_formalBaseLift`: chart changes along adic ring isomorphisms (with inverse multipliers)
  are isomorphisms of formal root charts;
* `formalAction`: the `μ_N` cover action `t ↦ ζ t` acts on `Spf R` by morphisms over `Spf A`
  (`formalAction_over`), with `formalAction_one`, `formalAction_mul`;
* `formalBaseLift_action`: chart changes are `μ_N`-equivariant.

SCOPE: one affine formal chart and its chart-change/automorphism morphisms. The actual gluing
over the original formal root chain (open immersions of the overlap pieces, a
`FormalScheme.GlueData`) is NOT done here. Nothing here identifies the chart with EtTh's `R_N`,
supplies the second theta/Kummer action, all-`N` coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open Polynomial AlgebraicGeometry CategoryTheory

universe u

namespace Iut.SourceFaithful.GateACuspRootFormalChart

open GateACuspRootAlgebra GateACuspRootSymmetry

/-! ### Adic completeness of finite free modules -/

section Complete

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Linear maps preserve congruence modulo `I^n`. -/
theorem smodEq_map_pow {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M') {n : ℕ} {x y : M}
    (h : x ≡ y [SMOD (I ^ n • ⊤ : Submodule A M)]) :
    f x ≡ f y [SMOD (I ^ n • ⊤ : Submodule A M')] := by
  rw [SModEq.sub_mem] at h ⊢
  rw [← map_sub]
  exact Submodule.smul_top_le_comap_smul_top (I ^ n) f h

/-- Surjective images of precomplete modules are precomplete. -/
theorem isPrecomplete_of_surjective {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [IsPrecomplete I M] (f : M →ₗ[A] M')
    (hf : Function.Surjective f) : IsPrecomplete I M' := by
  have hmap : ∀ n : ℕ, (I ^ n • ⊤ : Submodule A M).map f = I ^ n • ⊤ := by
    intro n
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  constructor
  intro g hg
  have hdiff : ∀ n : ℕ, ∃ c ∈ (I ^ n • ⊤ : Submodule A M), f c = g (n + 1) - g n := by
    intro n
    have h := SModEq.sub_mem.mp (hg (Nat.le_succ n))
    rw [← hmap] at h
    obtain ⟨c, hc, hcx⟩ := h
    exact ⟨-c, neg_mem hc, by rw [map_neg, hcx]; abel⟩
  choose c hc hcf using hdiff
  obtain ⟨b₀, hb₀⟩ := hf (g 0)
  set b : ℕ → M := fun n => b₀ + (Finset.range n).sum c with hb
  have hfb : ∀ n, f (b n) = g n := by
    intro n
    induction n with
    | zero => simpa [hb] using hb₀
    | succ n ih =>
      have hstep : b (n + 1) = b n + c n := by
        simp [hb, Finset.sum_range_succ, add_assoc]
      rw [hstep, map_add, ih, hcf n]
      abel
  have hbc : ∀ {m n : ℕ}, m ≤ n → b m ≡ b n [SMOD (I ^ m • ⊤ : Submodule A M)] := by
    intro m n hmn
    rw [SModEq.sub_mem]
    have hsum : b n - b m = (Finset.Ico m n).sum c := by
      simp only [hb]
      rw [← Finset.sum_range_add_sum_Ico c hmn]
      abel
    rw [show b m - b n = -(b n - b m) by abel, hsum]
    refine neg_mem (Submodule.sum_mem _ fun i hi => ?_)
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hi).1) (hc i)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹IsPrecomplete I M› @hbc
  refine ⟨f L, fun n => ?_⟩
  rw [SModEq.sub_mem, ← hfb n, ← map_sub, ← hmap]
  exact ⟨_, SModEq.sub_mem.mp (hL n), rfl⟩

/-- Finite products of a precomplete ring are precomplete. -/
theorem isPrecomplete_pi {ι : Type*} [Finite ι] [IsPrecomplete I A] :
    IsPrecomplete I (ι → A) := by
  classical
  have := Fintype.ofFinite ι
  constructor
  intro g hg
  have hcoord : ∀ i, ∀ {m n : ℕ}, m ≤ n →
      g m i ≡ g n i [SMOD (I ^ m • ⊤ : Submodule A A)] :=
    fun i m n hmn => smodEq_map_pow I (LinearMap.proj i) (hg hmn)
  choose L hL using fun i => IsPrecomplete.prec ‹IsPrecomplete I A› (hcoord i)
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  have hx : g n - L = ∑ i, LinearMap.single A (fun _ => A) i (g n i - L i) := by
    ext j; simp [Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact Submodule.smul_top_le_comap_smul_top (I ^ n) (LinearMap.single A (fun _ => A) i)
    (SModEq.sub_mem.mp (hL i n))

variable (θ : A) (N : ℕ)

/-- The root algebra is Noetherian over a Noetherian base. -/
theorem rootAlg_isNoetherianRing [IsNoetherianRing A] (hN : 0 < N) :
    IsNoetherianRing (RootAlg θ N) := by
  haveI := (rootPowerBasis θ N hN).finite
  exact isNoetherian_of_tower A inferInstance

/-- Hausdorffness is inherited along linear equivalences. -/
theorem isHausdorff_of_linearEquiv {M M' : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [IsHausdorff I M] (e : M ≃ₗ[A] M') : IsHausdorff I M' := by
  constructor
  intro x hx
  have h0 : e.symm x = 0 := IsHausdorff.haus ‹IsHausdorff I M› (e.symm x) fun n => by
    simpa using smodEq_map_pow I e.symm.toLinearMap (hx n)
  simpa using congrArg e h0

/-- Finite products of a Hausdorff ring are Hausdorff. -/
theorem isHausdorff_pi {ι : Type*} [IsHausdorff I A] : IsHausdorff I (ι → A) := by
  constructor
  intro x hx
  funext i
  exact IsHausdorff.haus ‹IsHausdorff I A› (x i) fun n => by
    simpa using smodEq_map_pow I (LinearMap.proj i) (hx n)

/-- **Finite free modules over an `I`-adically complete ring are `I`-adically complete.** -/
theorem isAdicComplete_of_basis {ι M : Type*} [Finite ι] [AddCommGroup M] [Module A M]
    [IsAdicComplete I A] (b : Module.Basis ι A M) : IsAdicComplete I M := by
  haveI : IsHausdorff I (ι → A) := isHausdorff_pi I
  haveI : IsPrecomplete I (ι → A) := isPrecomplete_pi I
  exact
    { toIsHausdorff := isHausdorff_of_linearEquiv I b.equivFun.symm
      toIsPrecomplete := isPrecomplete_of_surjective I b.equivFun.symm.toLinearMap
        b.equivFun.symm.surjective }

/-- **The root algebra is `I`-adically complete** (as an `A`-module) over an `I`-adically
complete base: it is finite free with basis `1, t, …, t^{N-1}`. No unit or Noetherian
assumption is needed. -/
theorem rootAlg_isAdicComplete [IsAdicComplete I A] (hN : 0 < N) :
    IsAdicComplete I (RootAlg θ N) :=
  isAdicComplete_of_basis I (rootPowerBasis θ N hN).basis

/-- The ideal of definition `I·R` of the root algebra. -/
abbrev rootIdeal : Ideal (RootAlg θ N) := I.map (algebraMap A (RootAlg θ N))

/-- The `I·R`-adic topology of the root algebra. -/
abbrev rootTopology : TopologicalSpace (RootAlg θ N) := (rootIdeal I θ N).adicTopology

/-- **The root algebra is an adic ring** for `I·R` with its adic topology. -/
theorem rootAlg_isAdicRing [IsAdicComplete I A] (hN : 0 < N) :
    letI := rootTopology I θ N
    IsAdicRing (rootIdeal I θ N) := by
  letI := rootTopology I θ N
  have hc : IsAdicComplete I (RootAlg θ N) := rootAlg_isAdicComplete I θ N hN
  exact
    { toIsAdicComplete := (IsAdicComplete.map_algebraMap_iff (S := RootAlg θ N) I (RootAlg θ N)).mpr hc
      isAdic := rfl }

end Complete

/-! ### The formal root chart -/

section Chart

variable {A : Type u} [CommRing A] [TopologicalSpace A] (I : Ideal A) [IsAdicRing I]
  (θ : A) (N : ℕ) (hN : 0 < N)

/-- **The affine formal root chart** `Spf A[t]/(t^N - θ)`. -/
def formalRootChart : FormalScheme.{u} :=
  letI := rootTopology I θ N
  haveI := rootAlg_isAdicRing I θ N hN
  FormalScheme.Spf (rootIdeal I θ N)

/-- **Its structure morphism** `Spf A[t]/(t^N - θ) ⟶ Spf A`, induced by the adic map `A → R`. -/
def formalRootChartMap : formalRootChart I θ N hN ⟶ FormalScheme.Spf I :=
  letI := rootTopology I θ N
  haveI := rootAlg_isAdicRing I θ N hN
  FormalSpectrum.spfMap I (rootIdeal I θ N) (algebraMap A (RootAlg θ N))
    (IsAdicHom.of_map I).le_comap

end Chart

/-! ### Functoriality: chart changes and the cover action -/

section Functorial

variable {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
  (I : Ideal A) (I' : Ideal A') (I'' : Ideal A'')
  {θ : A} {θ' : A'} {θ'' : A''} {N : ℕ}

/-- Composition of induced morphisms, with the composite continuity proof supplied. -/
theorem spf_comp_eq {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (I : Ideal R)
    (J : Ideal S) (K : Ideal T) (φ : R →+* S) (ψ : S →+* T) (hIJ : I ≤ J.comap φ)
    (hJK : J ≤ K.comap ψ) :
    FormalSpectrum.locallyRingedSpaceMap J K ψ hJK ≫ FormalSpectrum.locallyRingedSpaceMap I J φ hIJ =
      FormalSpectrum.locallyRingedSpaceMap I K (ψ.comp φ)
        (FormalSpectrum.le_comap_comp φ ψ hIJ hJK) :=
  (FormalSpectrum.locallyRingedSpaceMap_comp I J K φ ψ hIJ hJK _).symm

/-- The lift of an adic base map is adic for the extended ideals. -/
theorem baseLift_isAdicHom (σ : A →+* A') (hσ : IsAdicHom I I' σ) (v : A')
    (h : σ θ = v ^ N * θ') :
    IsAdicHom (rootIdeal I θ N) (rootIdeal I' θ' N) (baseLift σ v h) := by
  have hcomp : (baseLift σ v h).comp (algebraMap A (RootAlg θ N)) =
      (algebraMap A' (RootAlg θ' N)).comp σ := by
    ext a; exact baseLift_of σ v h a
  unfold IsAdicHom rootIdeal
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, hσ]

/-- The base morphism `Spf A' ⟶ Spf A` of locally ringed spaces. -/
abbrev baseMap (σ : A →+* A') (hσ : IsAdicHom I I' σ) :=
  FormalSpectrum.locallyRingedSpaceMap I I' σ hσ.le_comap

/-- The structure morphism of the formal root chart, as locally ringed spaces. -/
abbrev structMap (θ : A) (N : ℕ) :=
  FormalSpectrum.locallyRingedSpaceMap I (rootIdeal I θ N) (algebraMap A (RootAlg θ N))
    (IsAdicHom.of_map I).le_comap

/-- **The chart-change morphism** `Spf R' ⟶ Spf R` induced by the lift `t ↦ v t'`. -/
abbrev formalBaseLift (σ : A →+* A') (hσ : IsAdicHom I I' σ) (v : A')
    (h : σ θ = v ^ N * θ') :=
  FormalSpectrum.locallyRingedSpaceMap (rootIdeal I θ N) (rootIdeal I' θ' N) (baseLift σ v h)
    (baseLift_isAdicHom I I' σ hσ v h).le_comap

/-- **The chart-change square commutes**: the chart change lies over the base morphism. -/
theorem formalBaseLift_over (σ : A →+* A') (hσ : IsAdicHom I I' σ) (v : A')
    (h : σ θ = v ^ N * θ') :
    formalBaseLift I I' σ hσ v h ≫ structMap I θ N =
      structMap I' θ' N ≫ baseMap I I' σ hσ := by
  rw [← FormalSpectrum.locallyRingedSpaceMap_comp, ← FormalSpectrum.locallyRingedSpaceMap_comp]
  · apply FormalSpectrum.locallyRingedSpaceMap_congr
    ext a; exact baseLift_of σ v h a
  · exact (IsAdicHom.comp hσ (IsAdicHom.of_map I')).le_comap
  · exact (IsAdicHom.comp (IsAdicHom.of_map I) (baseLift_isAdicHom I I' σ hσ v h)).le_comap

/-- **Chart changes compose** (cocycle law): `lift(σ,v)` then `lift(τ,w)` is `lift(τσ, τ(v) w)`. -/
theorem formalBaseLift_comp (σ : A →+* A') (τ : A' →+* A'') (hσ : IsAdicHom I I' σ)
    (hτ : IsAdicHom I' I'' τ) (v : A') (w : A'') (h : σ θ = v ^ N * θ')
    (h' : τ θ' = w ^ N * θ'') :
    formalBaseLift I' I'' τ hτ w h' ≫ formalBaseLift I I' σ hσ v h =
      formalBaseLift I I'' (τ.comp σ) (IsAdicHom.comp hσ hτ) (τ v * w) (by
        rw [RingHom.comp_apply, h, map_mul, map_pow, h', mul_pow]; ring) := by
  rw [← FormalSpectrum.locallyRingedSpaceMap_comp]
  · apply FormalSpectrum.locallyRingedSpaceMap_congr
    exact baseLift_comp σ τ v w h h'
  · exact (IsAdicHom.comp (baseLift_isAdicHom I I' σ hσ v h)
      (baseLift_isAdicHom I' I'' τ hτ w h')).le_comap

/-- The identity lift induces the identity of the formal root chart. -/
theorem formalBaseLift_id :
    formalBaseLift I I (RingHom.id A) (IsAdicHom.id I) 1
      (by simp : (RingHom.id A) θ = 1 ^ N * θ) = 𝟙 _ := by
  rw [← FormalSpectrum.locallyRingedSpaceMap_id]
  apply FormalSpectrum.locallyRingedSpaceMap_congr
  exact baseLift_id

omit [CommRing A''] in
/-- Lifts depend only on the base map and the root multiplier. -/
theorem baseLift_congr {σ₁ σ₂ : A →+* A'} {v₁ v₂ : A'} (hσ : σ₁ = σ₂) (hv : v₁ = v₂)
    (h₁ : σ₁ θ = v₁ ^ N * θ') (h₂ : σ₂ θ = v₂ ^ N * θ') :
    baseLift σ₁ v₁ h₁ = baseLift σ₂ v₂ h₂ := by
  subst hσ hv; rfl

omit [CommRing A''] in
/-- **Chart changes along adic ring isomorphisms are isomorphisms of formal root charts**: if
`σ : A → A'`, `σ' : A' → A` are mutually inverse adic maps and the root multipliers satisfy
`σ' v · v' = 1`, `σ v' · v = 1`, then `lift(σ, v)` induces an isomorphism `Spf R' ≅ Spf R`
(inverse `lift(σ', v')`). This is the shape of the root-chart transition over a chain
transition (`t_i = u · t_{i+1}`). -/
theorem isIso_formalBaseLift (σ : A →+* A') (σ' : A' →+* A) (hσ : IsAdicHom I I' σ)
    (hσ' : IsAdicHom I' I σ') (v : A') (v' : A) (h : σ θ = v ^ N * θ')
    (h' : σ' θ' = v' ^ N * θ) (hσσ' : σ'.comp σ = RingHom.id A)
    (hσ'σ : σ.comp σ' = RingHom.id A') (hv : σ' v * v' = 1) (hv' : σ v' * v = 1) :
    IsIso (formalBaseLift I I' σ hσ v h) := by
  refine ⟨⟨formalBaseLift I' I σ' hσ' v' h', ?_, ?_⟩⟩
  · rw [formalBaseLift_comp, ← formalBaseLift_id I']
    exact FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _ (baseLift_congr hσ'σ hv' _ _)
  · rw [formalBaseLift_comp, ← formalBaseLift_id I]
    exact FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _ (baseLift_congr hσσ' hv _ _)

/-! #### The `μ_N` cover action on the formal root chart -/

/-- The cover action is the lift of the identity with root `ζ`. -/
theorem rootActionHom_eq_baseLift (ζ : A) (hζ : ζ ^ N = 1) :
    rootActionHom θ N ζ hζ =
      baseLift (RingHom.id A) ζ (by rw [RingHom.id_apply, hζ, one_mul]) := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [baseLift, rootActionHom]
  · rw [rootActionHom_root, baseLift_root]

/-- **The `μ_N` cover action** `t ↦ ζ t` on the formal root chart. -/
abbrev formalAction (θ : A) (N : ℕ) (ζ : A) (hζ : ζ ^ N = 1) :=
  formalBaseLift I I (RingHom.id A) (IsAdicHom.id I) ζ
    (by rw [RingHom.id_apply, hζ, one_mul] : (RingHom.id A) θ = ζ ^ N * θ)

/-- The cover action is by morphisms over `Spf A`. -/
theorem formalAction_over (ζ : A) (hζ : ζ ^ N = 1) :
    formalAction I θ N ζ hζ ≫ structMap I θ N = structMap I θ N := by
  rw [formalBaseLift_over, baseMap, FormalSpectrum.locallyRingedSpaceMap_id, Category.comp_id]

/-- The trivial root of unity acts trivially. -/
theorem formalAction_one :
    formalAction I θ N 1 (one_pow N) = 𝟙 _ :=
  formalBaseLift_id I

/-- **The action is a group action** (contravariantly composed): `act(η) ≫ act(ζ) = act(ζη)`. -/
theorem formalAction_mul (ζ η : A) (hζ : ζ ^ N = 1) (hη : η ^ N = 1) :
    formalAction I θ N η hη ≫ formalAction I θ N ζ hζ =
      formalAction I θ N (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) := by
  rw [formalBaseLift_comp]
  apply FormalSpectrum.locallyRingedSpaceMap_congr
  simp only [RingHom.id_apply, RingHom.id_comp]

/-- **Chart changes are `μ_N`-equivariant**: `act(σ ζ) ≫ lift = lift ≫ act(ζ)`. -/
theorem formalBaseLift_action (σ : A →+* A') (hσ : IsAdicHom I I' σ) (v : A')
    (h : σ θ = v ^ N * θ') (ζ : A) (hζ : ζ ^ N = 1) :
    formalAction I' θ' N (σ ζ) (by rw [← map_pow, hζ, map_one]) ≫ formalBaseLift I I' σ hσ v h =
      formalBaseLift I I' σ hσ v h ≫ formalAction I θ N ζ hζ := by
  rw [spf_comp_eq, spf_comp_eq]
  apply FormalSpectrum.locallyRingedSpaceMap_congr
  have := baseLift_action σ v h ζ hζ
  rw [rootActionHom_eq_baseLift, rootActionHom_eq_baseLift] at this
  exact this.symm

end Functorial

end Iut.SourceFaithful.GateACuspRootFormalChart
