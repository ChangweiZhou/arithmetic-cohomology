import FaltingsTheorem7bFinal
import FaltingsArakelovSerreDualityClosed
import FaltingsRRActualGlobalIso
import RequestProject.Deligne.A06T3XSigma

/-! # Theorem 7(b), complete: `hprin` derived from `ω̂ ≅ ω` (THETA_PACKAGE_PLAN fu44)

`faltingsElliptic_theorem7b_final` (rr/FaltingsTheorem7bFinal.lean) had one hypothesis that is
neither a citation nor a hypothesis of the paper: `hprin : FaltingsT7bCanonicalPrincipal` (the
divisor `E_w = ω̂ ⊗_w ℂ` is the divisor of a meromorphic function on every `X_w`). This file derives
it from the paper's own hypothesis that `ω̂` is the canonical divisor,
`eOmegaHat : O(ω̂) ≅ ω_{X/B}` (`omegaAdj C`), together with the GAGA citation `Γs` already present.

Note: in `faltingsElliptic_theorem7b_final` the divisor `omegaHat` is a free variable; nothing there
ties it to the canonical sheaf (`M.analytic` is vacuous when `E_w` is not principal). So `hprin`
cannot be derived without `eOmegaHat`; with it (the paper's definition of `ω̂`), it is.

## (1) Ranks: `h⁰(X_w, ω̂) = h¹(X_w, ω̂) = 1`, hence `dim L(E_w) = dim Ω(E_w) = 1`

* `O(ω̂)_w ≅ ω_w` (`eOmegaHat` pulled back; `faltingsT7c_pointHIso`: an isomorphism of sheaves gives
  linear isomorphisms of `pointH`);
* `h⁰(ω_w) = h¹(O_w)` (algebraic Serre duality, rank form, `arakelovAlgebraicSerreDualityRank_holds`,
  PROVED in the tree) `= dim Ω(0)` (GAGA `e1` at `O`, field of `Γs`) `= g = 1`;
* `h¹(ω_w) = h⁰(O_w)` (A06 `finrank_h0_unit_eq_h1_omega_proof`, PROVED) `= dim L(0)` (GAGA `e0` at `O`)
  `= 1` (Liouville);
* GAGA at the fold line `O(ω̂)` (field of `Γs`): `dim L(E_w) = h⁰`, `dim Ω(E_w) = h¹`.

## (2) A meromorphic function with divisor `E_w`

* **identity theorem** for every `L(D)` (`faltingsT7c_L_eq_zero_of_punctured`): an element vanishing
  on a punctured neighbourhood of one point of a preconnected `X_σ` is `0` (clopen argument with
  `MeromorphicAt.eventually_eq_zero_or_eventually_ne_zero`);
* hence a product of two non-zero elements is non-zero (`faltingsT7c_mulL_ne_zero`, orders add);
* at genus one the canonical divisor `K = div ω₀` is `0` (`deg K = 2g − 2 = 0`, `K ≥ 0`;
  `faltingsT7c_canonicalDivisor_eq_zero`), so `dim Ω(E) = h⁰(−E)`;
* `0 ≠ f ∈ L(−E)`, `0 ≠ g ∈ L(E)`: `f g ∈ L(0)` is a non-zero constant `c` (Liouville), and
  `(f, c⁻¹ g)` is an `XSigmaUnit E` (`faltingsT7c_xSigmaUnit_of_pair`). No residue theorem or
  degree of principal divisors is needed beyond what analytic Riemann–Roch already contains.

## Main results
* `faltingsT7c_xSigmaUnit_of_finrank_pos`: genus one, `L(E) ≠ 0`, `Ω(E) ≠ 0` ⇒ `E` principal.
* **`faltingsT7b_canonicalPrincipal_of_eOmegaHat`**: `FaltingsT7bCanonicalPrincipal` from
  `eOmegaHat` and `Γs`.
* **`faltingsElliptic_theorem7b_complete`** (+ `_abel`): Theorem 7(b) with hypotheses the citations
  `Γs`, `M`, `hT1` (or Abel + pair generation) and the paper's `eOmegaHat`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData ArithCoh.Theta.LambdaLine.FoldBridge
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether ArithCoh.Faltings.Lambda
open ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.TwistGeneration
open scoped Real Topology

namespace ArithCoh.Faltings.Elliptic

/-! ### The analytic part on one `X_σ` -/

section Analytic

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsT7cTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Punctured vanishing of an element of `L(D)` transfers between charts. -/
theorem faltingsT7c_L_trans_punctured {D : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) {x : ComplexRationalPoint C σ} {k l : I}
    (hk : x ∈ (φ k).source) (hl : x ∈ (φ l).source)
    (hx : f.val l =ᶠ[𝓝[≠] ((φ l) x)] 0) : f.val k =ᶠ[𝓝[≠] ((φ k) x)] 0 := by
  set T := (φ k).symm.trans (φ l)
  have hz : (φ k) x ∈ T.source := by
    refine ⟨(φ k).map_source hk, ?_⟩
    change (φ k).symm ((φ k) x) ∈ (φ l).source
    rw [(φ k).left_inv hk]
    exact hl
  have hTz : T ((φ k) x) = (φ l) x := by
    change (φ l) ((φ k).symm ((φ k) x)) = _
    rw [(φ k).left_inv hk]
  have hcont : Tendsto T (𝓝[≠] ((φ k) x)) (𝓝[≠] ((φ l) x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := T.continuousAt hz
      rw [ContinuousAt, hTz] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz), self_mem_nhdsWithin]
        with w hw hne
      intro h
      apply hne
      have h' : T w = T ((φ k) x) := by rw [hTz]; exact h
      exact T.injOn hw hz h'
  filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz), hcont.eventually hx]
    with w hw hw0
  simp only [Pi.zero_apply] at hw0 ⊢
  rw [f.property.2.2.1 k l w hw, hw0]

/-- **Identity theorem for `L(D)`**: on a preconnected `X_σ`, an element of `L(D)` vanishing on a
punctured neighbourhood of one point (in one chart) is zero. -/
theorem faltingsT7c_L_eq_zero_of_punctured [PreconnectedSpace (ComplexRationalPoint C σ)]
    {D : ComplexFibreAnalyticDivisor C σ} (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    {q : ComplexRationalPoint C σ} {i : I} (hi : q ∈ (φ i).source)
    (h : f.val i =ᶠ[𝓝[≠] ((φ i) q)] 0) : f = 0 := by
  classical
  have hprop : ∀ (k : I) (z₀ : ℂ), f.val k =ᶠ[𝓝[≠] z₀] 0 →
      ∀ᶠ z in 𝓝 z₀, f.val k =ᶠ[𝓝[≠] z] 0 := by
    intro k z₀ h0
    have h1 := eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 h0)
    filter_upwards [h1] with z hz
    by_cases hzz : z = z₀
    · rw [hzz]
      exact h0
    · have h2 := hz hzz
      rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hzz)] at h2
      exact nhdsWithin_le_nhds h2
  let Z : Set (ComplexRationalPoint C σ) :=
    {x | ∃ k : I, x ∈ (φ k).source ∧ f.val k =ᶠ[𝓝[≠] ((φ k) x)] 0}
  have hZopen : IsOpen Z := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨k, hk, hx⟩
    have h1 := ((φ k).continuousAt hk).eventually (hprop k _ hx)
    filter_upwards [h1, (φ k).open_source.mem_nhds hk] with y hy hyk
    exact ⟨k, hyk, hy⟩
  have hZcl : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
    have hz : (φ k) x ∈ (φ k).target := (φ k).map_source hk
    rcases (complexFibreRRL_meromorphicAt f hz).eventually_eq_zero_or_eventually_ne_zero with
      h0 | hne
    · exact absurd ⟨k, hk, h0⟩ hx
    · have h2 := eventually_nhdsWithin_iff.1 hne
      have h3 := ((φ k).continuousAt hk).eventually h2.eventually_nhds
      filter_upwards [h3, (φ k).open_source.mem_nhds hk] with y hy hyk
      rintro ⟨l, hl, hyl⟩
      have hyk' := faltingsT7c_L_trans_punctured f hyk hl hyl
      by_cases hxy : y = x
      · rw [hxy] at hyk hyk'
        exact hx ⟨k, hyk, hyk'⟩
      · have hne' : (φ k) y ≠ (φ k) x := fun h => hxy ((φ k).injOn hyk hk h)
        have h4 : ∀ᶠ w in 𝓝[≠] ((φ k) y), False := by
          filter_upwards [hyk', nhdsWithin_le_nhds hy,
            nhdsWithin_le_nhds (eventually_ne_nhds hne')] with w hw0 hw1 hw2
          exact hw1 hw2 hw0
        obtain ⟨_, hF⟩ := h4.exists
        exact hF
  have hZuniv : Z = Set.univ := (show IsClopen Z from ⟨hZcl, hZopen⟩).eq_univ ⟨q, i, hi, h⟩
  apply Subtype.ext
  funext k z
  change f.val k z = 0
  by_cases hz : z ∈ (φ k).target
  · have hmem : (φ k).symm z ∈ Z := hZuniv ▸ Set.mem_univ _
    obtain ⟨l, hl, hlz⟩ := hmem
    have hk' := faltingsT7c_L_trans_punctured f ((φ k).map_target hz) hl hlz
    rw [(φ k).right_inv hz] at hk'
    by_cases hD : D ((φ k).symm z) = 0
    · have hc := (f.property.1 k z hz hD).continuousAt
      have t1 : Tendsto (f.val k) (𝓝[≠] z) (𝓝 (f.val k z)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (f.val k) (𝓝[≠] z) (𝓝 0) :=
        (tendsto_const_nhds (x := (0 : ℂ))).congr' hk'.symm
      exact tendsto_nhds_unique t1 t2
    · exact (f.property.2.1 k z hz hD).1
  · exact f.property.2.2.2 k z hz

/-- **A product of two non-zero meromorphic functions is non-zero.** -/
theorem faltingsT7c_mulL_ne_zero [ConnectedSpace (ComplexRationalPoint C σ)]
    {A B D' : ComplexFibreAnalyticDivisor C σ} (hle : ∀ q, B q + A q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth A)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth B) (hf : f ≠ 0) (hg : g ≠ 0) :
    xSigmaMulL A B D' hle f g ≠ 0 := by
  intro h0
  obtain ⟨x⟩ := (inferInstance : Nonempty (ComplexRationalPoint C σ))
  obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
  have hz : (φ k) x ∈ (φ k).target := (φ k).map_source hk
  have hfm := complexFibreRRL_meromorphicAt f hz
  have hgm := complexFibreRRL_meromorphicAt g hz
  have hfo : meromorphicOrderAt (f.val k) ((φ k) x) ≠ ⊤ := fun ht =>
    hf (faltingsT7c_L_eq_zero_of_punctured f hk (meromorphicOrderAt_eq_top_iff.1 ht))
  have hgo : meromorphicOrderAt (g.val k) ((φ k) x) ≠ ⊤ := fun ht =>
    hg (faltingsT7c_L_eq_zero_of_punctured g hk (meromorphicOrderAt_eq_top_iff.1 ht))
  have hprod : meromorphicOrderAt (f.val k * g.val k) ((φ k) x) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [xSigmaMulLFun_eventually hle f g hz] with w hw
    have hw' : (xSigmaMulL A B D' hle f g).val k w = f.val k w * g.val k w := hw
    rw [h0] at hw'
    exact hw'.symm
  rw [meromorphicOrderAt_mul hfm hgm] at hprod
  exact (WithTop.add_eq_top.1 hprod).elim hfo hgo

/-- **`E` is principal if `L(−E)` and `L(E)` are both non-zero**: for `0 ≠ f ∈ L(−E)`,
`0 ≠ g ∈ L(E)`, `f g ∈ L(0)` is a non-zero constant `c`, and `(f, c⁻¹ g)` is an `XSigmaUnit E`. -/
theorem faltingsT7c_xSigmaUnit_of_pair [ConnectedSpace (ComplexRationalPoint C σ)]
    {E : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (-E))
    (g : complexFibreAnalyticLSubmodule C σ hSmooth E) (hf : f ≠ 0) (hg : g ≠ 0) :
    Nonempty (XSigmaUnit C σ hSmooth E) := by
  classical
  have hle : ∀ q, E q + (-E) q ≤ (0 : ComplexFibreAnalyticDivisor C σ) q := fun q => by simp
  obtain ⟨c, hc⟩ := complexFibreAnalyticL_zero_eq_const C σ hSmooth (xSigmaMulL (-E) E 0 hle f g)
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply faltingsT7c_mulL_ne_zero hle f g hf hg
    rw [hc]
    apply Subtype.ext
    funext i z
    change (if z ∈ (φ i).target then (0 : ℂ) else 0) = 0
    split_ifs <;> rfl
  refine ⟨⟨f, c⁻¹ • g, fun i z hz hE => ?_⟩⟩
  have hS : (φ i).symm z ∉ mulSupp (-E) E 0 :=
    not_mem_mulSupp_iff.2 ⟨by simp [hE], hE, rfl⟩
  have h1 := xSigmaMulL_val hle f g hz hS
  rw [hc] at h1
  change (if z ∈ (φ i).target then c else 0) = _ at h1
  rw [if_pos hz] at h1
  change f.val i z * (c⁻¹ * g.val i z) = 1
  rw [mul_left_comm, ← h1, inv_mul_cancel₀ hc0]

/-- **At genus one the canonical divisor `div ω₀` is zero** (`deg = 2g − 2 = 0`, effective). -/
theorem faltingsT7c_canonicalDivisor_eq_zero [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1)
    {ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth} (hω₀ : ω₀ ≠ 0) :
    complexFibreRRCanonicalDivisor hω₀ = 0 := by
  set Kd := complexFibreRRCanonicalDivisor hω₀ with hKd
  have hRR := (complexFibreAnalyticRiemannRoch_of_genus_pos C σ hSmooth
    (by rw [hg]; norm_num) Kd).2.2
  have h1 := complexFibreAnalyticOmega_finrank_eq hω₀ Kd
  have h2 := complexFibreAnalyticOmega_finrank_eq hω₀ 0
  rw [← hKd, sub_self, complexFibreAnalyticL_zero_finrank] at h1
  rw [← hKd, sub_zero, complexFibreAnalyticOmega_zero_finrank, hg] at h2
  rw [h1, ← h2, hg] at hRR
  have hdeg : complexFibreAnalyticDivisorDeg Kd = 0 := by
    push_cast at hRR
    omega
  have hs : ∑ x ∈ Kd.support, Kd x = 0 := hdeg
  have hnn : ∀ q, 0 ≤ Kd q := complexFibreRRCanonicalDivisor_nonneg hω₀
  ext q
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_contra hq
  have hmem : q ∈ Kd.support := Finsupp.mem_support_iff.2 hq
  have hle : Kd q ≤ ∑ x ∈ Kd.support, Kd x :=
    Finset.single_le_sum (f := fun x => Kd x) (fun x _ => hnn x) hmem
  have := hnn q
  omega

/-- **Genus one: `L(E) ≠ 0` and `Ω(E) ≠ 0` force `E` principal** (`Ω(E) ≅ L(−E)` since `K = 0`). -/
theorem faltingsT7c_xSigmaUnit_of_finrank_pos [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : complexFibreAnalyticGenus C σ hSmooth = 1) (E : ComplexFibreAnalyticDivisor C σ)
    (hL : 0 < finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E))
    (hΩ : 0 < finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E)) :
    Nonempty (XSigmaUnit C σ hSmooth E) := by
  obtain ⟨ω₀, hω₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < complexFibreAnalyticGenus C σ hSmooth by rw [hg]; norm_num)
  have hdim := complexFibreAnalyticOmega_finrank_eq hω₀ E
  rw [faltingsT7c_canonicalDivisor_eq_zero hg hω₀, zero_sub] at hdim
  rw [hdim] at hΩ
  haveI := Module.nontrivial_of_finrank_pos hL
  haveI := Module.nontrivial_of_finrank_pos hΩ
  obtain ⟨g, hg0⟩ := exists_ne (0 : complexFibreAnalyticLSubmodule C σ hSmooth E)
  obtain ⟨f, hf0⟩ := exists_ne (0 : complexFibreAnalyticLSubmodule C σ hSmooth (-E))
  exact faltingsT7c_xSigmaUnit_of_pair f g hf0 hg0

end Analytic

/-! ### Functoriality of `pointH` for isomorphisms -/

section PointH

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- An isomorphism of sheaves on `X_σ` induces linear isomorphisms of cohomology. -/
def faltingsT7c_pointHIso {M N : (complexFibre C σ).Modules} (e : M ≅ N) (q : ℕ) :
    pointH C σ M q ≃ₗ[ℂ] pointH C σ N q := by
  refine LinearEquiv.ofLinear (cohomologyLinearMap (baseHom (complexFibreMap C σ)) e.hom q)
    (cohomologyLinearMap (baseHom (complexFibreMap C σ)) e.inv q) ?_ ?_
  · ext x
    change H'map ((moduleSheafToAb (complexFibre C σ)).map e.hom) q ⊤
      (H'map ((moduleSheafToAb (complexFibre C σ)).map e.inv) q ⊤ x) = x
    rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, H'map_id]
  · ext x
    change H'map ((moduleSheafToAb (complexFibre C σ)).map e.inv) q ⊤
      (H'map ((moduleSheafToAb (complexFibre C σ)).map e.hom) q ⊤ x) = x
    rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
      CategoryTheory.Functor.map_id, H'map_id]

end PointH

/-! ### `hprin` from `eOmegaHat`, and Theorem 7(b) -/

section Complete

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local instance faltingsT7cPlaceTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding

variable (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (omegaHat : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (hg : ∀ w : InfinitePlace K,
    complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth = 1)
  [∀ w : InfinitePlace K,
    ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Aw[" w "]" => faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)
local notation "hCw[" w "]" => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth hGI
local notation "Ew[" w "]" => actualRRDivisorAtPlace C.toProjectiveFlatRelativeCurve hregular hdim
  (InfinitePlace.embedding w) omegaHat
local notation "Uw[" w "]" => faltingsEllipticGenusOneUniformization hGI (InfinitePlace.embedding w)
  (hg w)
local notation "ν0S" => fun w : InfinitePlace K => faltingsLambdaNu0Serre C.toProjectiveFlatRelativeCurve
  (InfinitePlace.embedding w) hSmooth (P w) (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI
local notation "hν0SHom" => fun (w : InfinitePlace K) (c : ℂ) x => faltingsLambdaNu0Serre_smul
  C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
  (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI c x
local notation "hν0SPos" => fun (w : InfinitePlace K) x hx => faltingsLambdaNu0Serre_pos
  C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w)
  (faltingsEllipticGenusOneDensity hGI (InfinitePlace.embedding w) (hg w)) hGI x hx

/-- **`h⁰(X_w, ω̂) = 1`**: `O(ω̂)_w ≅ ω_w`, algebraic Serre duality `h⁰(ω) = h¹(O)`, GAGA at `O`
(`H¹(O) ≅ Ω(0)^∨`) and `dim Ω(0) = g = 1`. -/
theorem faltingsT7c_omegaHat_h0
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (w : InfinitePlace K) :
    finrank ℂ (pointH C₀ w.embedding
      (complexLine C₀ w.embedding (RR.divisorSheaf C₀ hregular hdim omegaHat)) 0) = 1 := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
  have eL := (Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmegaHat
  have hS := arakelovAlgebraicSerreDualityRank_holds C w.embedding hSmooth
  have hO := ((Γs w).toGaga.gaga (complexLine C₀ w.embedding O) 0 FoldLine.unit).e1.finrank_eq
  rw [Subspace.dual_finrank_eq] at hO
  have hΩ0 : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ w.embedding hSmooth 0) = 1 := by
    rw [complexFibreAnalyticOmega_zero_finrank, hg w]
  exact (faltingsT7c_pointHIso C₀ w.embedding eL 0).finrank_eq.trans
    (hS.symm.trans (hO.trans hΩ0))

/-- **`h¹(X_w, ω̂) = 1`**: `O(ω̂)_w ≅ ω_w`, `h¹(ω) = h⁰(O)` (A06), GAGA at `O` and Liouville. -/
theorem faltingsT7c_omegaHat_h1
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (w : InfinitePlace K) :
    finrank ℂ (pointH C₀ w.embedding
      (complexLine C₀ w.embedding (RR.divisorSheaf C₀ hregular hdim omegaHat)) 1) = 1 := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
  have eL := (Scheme.Modules.pullback (complexFibreι C₀ w.embedding)).mapIso eOmegaHat
  have hA := ArithCoh.Deligne.A06.T3.finrank_h0_unit_eq_h1_omega_proof C w.embedding hSmooth
    (ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso C w.embedding hSmooth)
  have hO := ((Γs w).toGaga.gaga (complexLine C₀ w.embedding O) 0 FoldLine.unit).e0.finrank_eq
  have hL0 : finrank ℂ (complexFibreAnalyticLSubmodule C₀ w.embedding hSmooth 0) = 1 :=
    complexFibreAnalyticL_zero_finrank C₀ w.embedding hSmooth
  exact (faltingsT7c_pointHIso C₀ w.embedding eL 1).finrank_eq.trans
    (hA.symm.trans (hO.trans hL0))

/-- **`hprin` DERIVED**: `E_w = ω̂ ⊗_w ℂ` is the divisor of a meromorphic function on every `X_w`,
from `eOmegaHat : O(ω̂) ≅ ω_{X/B}` (the paper's definition of `ω̂`) and the GAGA citation `Γs`:
`dim L(E_w) = h⁰(ω̂) = 1`, `dim Ω(E_w) = h¹(ω̂) = 1`, then `faltingsT7c_xSigmaUnit_of_finrank_pos`. -/
theorem faltingsT7b_canonicalPrincipal_of_eOmegaHat
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI) :
    FaltingsT7bCanonicalPrincipal C hregular hdim hSmooth omegaHat := by
  intro w
  letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
  have c := (Γs w).toGaga.gaga _ _ (foldLine_divisor (C := C₀) (hregular := hregular)
    (hdim := hdim) (σ := w.embedding) omegaHat)
  have h0 := faltingsT7c_omegaHat_h0 C hregular hdim hSmooth P hGI omegaHat hg eOmegaHat Γs w
  have h1 := faltingsT7c_omegaHat_h1 C hregular hdim hSmooth P hGI omegaHat hg eOmegaHat Γs w
  have hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ w.embedding hSmooth (Ew[w])) = 1 :=
    c.e0.finrank_eq.symm.trans h0
  have hΩ' := c.e1.finrank_eq
  rw [Subspace.dual_finrank_eq] at hΩ'
  have hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ w.embedding hSmooth (Ew[w])) = 1 :=
    hΩ'.symm.trans h1
  exact faltingsT7c_xSigmaUnit_of_finrank_pos (hg w) _ (by rw [hL]; norm_num)
    (by rw [hΩ]; norm_num)

/-- **Faltings, Theorem 7(b) (p. 419), complete**: `χ(ω̂) = (1/12) Σ_v δ_v` for `λ₁ = λ(RΓ(ω̂))` with
the Theorem-1 metric normalised by `ν0 := faltingsLambdaNu0Serre`, `δ_v = log q_v · #(singular points
of F_v)`, `δ_w = −ε_w log((2π)¹² ‖Δ‖(τ_w))`.

Hypotheses besides the paper's context (`C` LCI, integral, regular of dimension `≤ 2`, generically
smooth, geometrically irreducible, genus one at every `w`, and **`ω̂` the canonical divisor**:
`eOmegaHat : O(ω̂) ≅ ω_{X/B}`): only the three classical citations
* `Γs` — GAGA + Serre duality (`FaltingsGagaSerreBase`);
* `M` — Mumford/Deligne (`FaltingsEllipticMumfordAnalyticInput`);
* `hT1` — T1-ii (`XSigmaT1iiGeneral`).
`hprin` is DERIVED (`faltingsT7b_canonicalPrincipal_of_eOmegaHat`). The instance
`[∀ w, ConnectedSpace X_w]` is derivable (`faltingsT7b_connectedSpace`). -/
theorem faltingsElliptic_theorem7b_complete
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P (ν0S) (hν0SHom) (hν0SPos)
      hGI omegaHat hg (fun w => (Γs w).toFaltingsGagaCanonicalBase))
    (hT1 : ∀ w : InfinitePlace K, XSigmaT1iiGeneral C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w])) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        (ν0S) (hν0SHom) (hν0SPos) omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_final C hregular hdim hSmooth P hGI omegaHat hg Γs M
    (faltingsT7b_canonicalPrincipal_of_eOmegaHat C hregular hdim hSmooth P hGI omegaHat hg
      eOmegaHat Γs) hT1

/-- **Theorem 7(b), complete, with T1-ii from Abel + pair generation.** -/
theorem faltingsElliptic_theorem7b_complete_abel
    (eOmegaHat : RR.divisorSheaf C₀ hregular hdim omegaHat ≅ omegaAdj C)
    (Γs : ∀ w : InfinitePlace K,
      letI := complexFibreMap_smoothOfRelativeDimensionOne C₀ w.embedding hSmooth
      FaltingsGagaSerreBase C₀ w.embedding hSmooth (P w) (Aw[w]) (hCw[w]) hregular hdim hGI)
    (M : FaltingsEllipticMumfordAnalyticInput C hregular hdim hSmooth P (ν0S) (hν0SHom) (hν0SPos)
      hGI omegaHat hg (fun w => (Γs w).toFaltingsGagaCanonicalBase))
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint C₀ w.embedding)
    (hAbel : ∀ w : InfinitePlace K, XSigmaAbelPrincipal C w.embedding hSmooth (P w)
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w))
    (hgen : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated C w.embedding hSmooth (P w) hGI
      (by rw [hg w]; exact one_pos) (hCw[w]) (p₀ w)) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P (fun w => Aw[w]) (fun w => hCw[w])
        (ν0S) (hν0SHom) (hν0SPos) omegaHat =
      (1 / 12 : ℝ) *
        ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C₀ v) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log ((2 * π) ^ 12 *
            faltingsEllipticDeltaNorm (Uw[w]).τ)) :=
  faltingsElliptic_theorem7b_final_abel C hregular hdim hSmooth P hGI omegaHat hg Γs M
    (faltingsT7b_canonicalPrincipal_of_eOmegaHat C hregular hdim hSmooth P hGI omegaHat hg
      eOmegaHat Γs) p₀ hAbel hgen

end Complete

end ArithCoh.Faltings.Elliptic

#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_L_trans_punctured
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_L_eq_zero_of_punctured
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_mulL_ne_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_xSigmaUnit_of_pair
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_canonicalDivisor_eq_zero
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_xSigmaUnit_of_finrank_pos
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_pointHIso
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_omegaHat_h0
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7c_omegaHat_h1
#print axioms ArithCoh.Faltings.Elliptic.faltingsT7b_canonicalPrincipal_of_eOmegaHat
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_complete
#print axioms ArithCoh.Faltings.Elliptic.faltingsElliptic_theorem7b_complete_abel
