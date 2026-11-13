import FaltingsTheorem4OnTheta
import FaltingsTheorem5Closed
import FaltingsArithmeticBaseChange

/-! # Faltings 1984, Theorem 4(c), last assertion, 4(d) WITHOUT the index restriction (base change)

Faltings, *Calculus on arithmetic surfaces*, pp. 391, 408–410. Roadmap Rev 8.7.

## (1) The problem, proved
Every Theorem-4 row of rr/FaltingsHodgeIndex*.lean, rr/FaltingsTheorem4Families.lean,
rr/FaltingsTheorem4Theta.lean, rr/FaltingsTheorem4OnTheta.lean takes H05 (`FaltingsHodgeH05 T`), whose
field `exists_base` is a `K`-rational divisor of degree `g − 1`:
* `faltingsHodgeH05_exists_degree`, `faltingsHodgeH05_index_dvd`: H05 ⇒ every `d` dividing all
  degrees of divisors of `X_K` divides `g − 1`, i.e. **index(X_K) ∣ g − 1**;
* `not_faltingsHodgeH05_of_index`: if the index does not divide `g − 1`, H05 is UNSATISFIABLE and
  those rows are vacuous for `X` (for `g = 1` never; for `g ≥ 2` e.g. genus-2 curves of index 2);
* `faltingsThetaOffThetaBase_exists`: the Rev 8.6 hypothesis `FaltingsThetaOffThetaBase T` needs a
  degree-`(g − 1)` divisor OFF `Θ` (fails also when `Pic^{g−1}(X_K)(K) ⊂ Θ`);
* `faltingsTheorem5ThetaInputsAll_forces_index`: the citation `FaltingsTheorem5ThetaInputsAll`
  (rr/FaltingsTheorem5Closed.lean, used by the Theorem-5 finals) asserts that EVERY minimal surface of
  genus `g` has index dividing `g − 1`: it is FALSE as stated (reported, not edited here).

## (2) The fix (Faltings: pass to a finite extension `K'`)
* **Core** `FaltingsTheorem4Core N X`: the last assertion, the radical of 4(c) and negative
  definiteness of `⟂ V` families with ℤ-independent classes. 4(d) needs only the core (+ H12):
  `faltingsHodge_theorem4d_core` (the proofs of `…_minus_lower/upper` re-run with the core).
  `faltingsTheorem4Core_onTheta`: the Rev 8.6 rows give the core on a surface with an off-`Θ` base.
* **Transfer** `faltingsTheorem4Core_of_baseChange`: along `pb : Div(X) → Div(X')` with
  `(pb D, pb E) = [K':K](D, E)`, `pb(Σ r_w F_w) = Σ r_{w'|K} F_{w'}`, `⟂ V` preserved and torsion
  reflected, the core descends. Degrees are preserved (PROVED, `faltingsHodgeDeg_pullback`, from the
  pairing with `Σ_w F_w` and `[K' : ℚ] = [K : ℚ][K' : K]`). Torsion in `Pic⁰` is checked carefully:
  `O(π^*D)` torsion over `K'` ⇒ `O(D)` torsion over `K` is the norm argument `N ∘ π^* = [K' : K]`
  (`N(div f') = div(N f')`, the rest vertical + archimedean), a field of the citation; numerical
  triviality is NOT transported (it would need `π_*`): H11 is derived on `X` from the radical.
* `pair_self_eq_zero_of_torsion` (index-free, no theta input): `D ⟂ V`, `deg D = 0`, torsion ⇒
  `(D, D) = 0` (trivial classes are orthogonal to such `D`).

## The citations (named, classical)
* **`FaltingsResolvedBaseChangeOffTheta g N`** (NEW; the minimal extension of
  `FaltingsArithmeticBaseChange`, bundled as `FaltingsArithmeticBaseChangeResolved`). None of the
  three fields of `FaltingsArithmeticBaseChange` applies: `intersection`/`haarChi` need the PLAIN fibre
  product `X ×_{O_K} O_{K'}` to be regular (false in general when `K'/K` ramifies at a singular point of
  a fibre; no `ActualRRBaseChangeModel` exists then), and `semistableSections` needs `X` minimal and
  only gives `ω̂`-pairings, no divisor pullback. The new field: for `X` of genus `g` there are `K'/K`
  finite, the regular semi-stable model `X'` (minimal resolution of the `A_n` singularities of the
  base change; Lipman 1978, Liu 10.3), `π : X' → X` over `O_K → O_{K'}`, `pb = π^*`, and `E₀` of
  degree `g − 1` off `Θ` over `K'`, with: `X'` of genus `g`; `X'_{w'}(ℂ) ≅ X_w(ℂ)` (as sets, same
  genus); `π^*F_w = Σ_{w'|w} F_{w'}`; the projection formula `(π^*D, π^*E) = deg π·(D, E)`,
  `deg π = [K' : K]` (finite part: lengths under the finite flat `O_K → O_{K'}`, exceptional curves
  contracted; archimedean: `Σ_{w'|w} ε_{w'} = [K':K] ε_w`, Arakelov Green functions transported);
  `(π^*D, V') = (D, π_*V') = 0` for `D ⟂ V`; the norm argument for torsion. Existence of `K'` and
  `E₀`: `X_{K'}` has a rational point once `K'` contains the residue field of a closed point of `X_K`,
  then every class of `Pic^{g−1}(X_{K'})(K')` is a divisor; `Pic^{g−1}(K̄) ⊄ Θ` and `K̄` is the union
  of finite extensions, so some `K'` has a degree-`(g−1)` point off `Θ` (not proved in Lean: the
  tree has no construction of closed points of `X_K`; recorded in the citation). True at the
  canonical normalization `N` (`P, A` the Arakelov data), the only `N` at which it is asserted.
* **`FaltingsTheorem4OnThetaInputsAll g N`**: the Rev 8.6 citations (Γb, Jacobi/Abel/pair
  generation with base points, `T` + H05, H07, `FaltingsThetaConcreteWeil`, `O(E₀) ∈ P`) on every
  surface of genus `g` WITH a degree-`(g − 1)` divisor `E₀` off `Θ` (satisfiable there, unlike
  `FaltingsTheorem5ThetaInputsAll`); `FaltingsThetaOffThetaShiftsAll` (classical, Rev 8.6) and
  `FaltingsNormalizationMuArAll N` (`A = μ_Ar`, the paper's normalization) on every surface.

## Final theorems (no index hypothesis, no `FaltingsThetaOffThetaBase`, no `FaltingsThetaOnTheta`)
`faltingsHodge_index_nonpos_index` (last assertion), `faltingsHodge_perp_square_zero_iff_index`
(4(c) radical), `faltingsHodge_numTrivial_torsion_index` (H11), `faltingsHodge_jacobian_negDef_index`
(4(c) Gram form), `faltingsHodge_theorem4d_index` (4(d), + H12), `faltingsHodge_theorem4c_index`
(4(c) with `ĥ` read over `K'`: `(D, D) = −2[K:ℚ]·ĥ_{K'}(π^*D)`; a theta datum on `X` itself cannot
be pinned when index ∤ g − 1). Hypotheses: paper (`X` of genus `g`, `g(X_w) > 0`, `X_w(ℂ)` connected,
`2 ≤ g` for 4(d)) and the four citations above (+ H12 for 4(d)).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.Arithmetic
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.HodgeIndex ArithCoh.Faltings.Theta4
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Theta4Index

local instance faltingsT4IndexPointTopology {L : Type} [Field L] [NumberField L]
    (C : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-! ### (1) The vacuity: H05 forces the index of `X_K` to divide `g − 1` -/

section Vacuity

variable {g : ℕ} {N : FaltingsModuliNormalization g}
  {K : Type} [Field K] [NumberField K] {X : FaltingsModuliSurface K}

/-- `d` divides the degree of every divisor of `X_K` (i.e. `d` divides the index of `X_K`, the
generator of the image of `deg : Div(X_K) → ℤ`, which is the gcd of the degrees of the closed points). -/
def FaltingsHodgeDegreesDivisibleBy (X : FaltingsModuliSurface K) (d : ℤ) : Prop :=
  ∀ D : RR.Divisor X.C₀, ∃ z : ℤ, faltingsHodgeDeg X D = ((d * z : ℤ) : ℝ)

/-- **H05 forces a `K`-rational divisor of degree `g − 1`.** -/
theorem faltingsHodgeH05_exists_degree (T : FaltingsHodgeThetaData N X)
    (h05 : FaltingsHodgeH05 T) : ∃ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 :=
  let ⟨E, hE, _⟩ := h05.exists_base
  ⟨E, hE⟩

/-- **H05 ⇒ index ∣ g − 1**: every `d` dividing all degrees divides `g − 1`. -/
theorem faltingsHodgeH05_index_dvd (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (d : ℤ) (hd : FaltingsHodgeDegreesDivisibleBy X d) : d ∣ (g : ℤ) - 1 := by
  obtain ⟨E, hE⟩ := faltingsHodgeH05_exists_degree T h05
  obtain ⟨z, hz⟩ := hd E
  refine ⟨z, ?_⟩
  have : ((d * z : ℤ) : ℝ) = (((g : ℤ) - 1 : ℤ) : ℝ) := by rw [← hz, hE]; push_cast; ring
  exact_mod_cast this.symm

/-- **The vacuity**: if the index of `X_K` does not divide `g − 1`, H05 is unsatisfiable, so every
Theorem-4 row taking `h05 : FaltingsHodgeH05 T` is vacuous for `X`. -/
theorem not_faltingsHodgeH05_of_index (d : ℤ) (hd : FaltingsHodgeDegreesDivisibleBy X d)
    (hnd : ¬ d ∣ (g : ℤ) - 1) (T : FaltingsHodgeThetaData N X) : ¬ FaltingsHodgeH05 T :=
  fun h05 => hnd (faltingsHodgeH05_index_dvd T h05 d hd)

/-- The Rev 8.6 hypothesis `FaltingsThetaOffThetaBase T` forces a degree `g − 1` divisor OFF `Θ`
(it fails when the index does not divide `g − 1`, and when `Pic^{g−1}(X_K)(K) ⊂ Θ`). -/
theorem faltingsThetaOffThetaBase_exists (T : FaltingsHodgeThetaData N X)
    (h : FaltingsThetaOffThetaBase N X T) :
    ∃ E : RR.Divisor X.C₀, faltingsHodgeDeg X E = (g : ℝ) - 1 ∧ OffTheta X.C X.regular X.dim E :=
  let ⟨E, hE, _, hO⟩ := h
  ⟨E, hE, hO⟩

/-- **`FaltingsTheorem5ThetaInputsAll` asserts that EVERY minimal surface of genus `g` has a
`K`-rational divisor of degree `g − 1`** (index ∣ g − 1). This is false classically (e.g. genus-2
curves of index 2), so the citation `FaltingsTheorem5ThetaInputsAll` (rr/FaltingsTheorem5Closed.lean)
is a FALSE hypothesis as stated. -/
theorem faltingsTheorem5ThetaInputsAll_forces_index (hT4 : FaltingsTheorem5ThetaInputsAll g N)
    (K' : Type) [Field K'] [NumberField K'] (X' : FaltingsModuliSurface K')
    (hgen : FaltingsModuliHasGenus N X' g) (hmin : FaltingsModuliMinimal N X') :
    ∃ E : RR.Divisor X'.C₀, faltingsHodgeDeg X' E = (g : ℝ) - 1 := by
  obtain ⟨T, h05, -, -⟩ := hT4 K' X' hgen hmin
  exact faltingsHodgeH05_exists_degree T h05

end Vacuity

/-! ### (2) The index-free core of Theorem 4 on one surface -/

section Core

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The three consequences of Theorem 4(c) used by the last assertion, H11 and 4(d):
the last assertion; the radical of 4(c) (`D ⟂ V`, `deg D = 0`, `(D, D) = 0` ⇒ `O(D)` torsion);
negative definiteness of `D'_1, …, D'_r ⟂ V` of degree 0 with ℤ-independent classes. -/
structure FaltingsTheorem4Core : Prop where
  nonpos : FaltingsHodgeIndexNonpos N X
  radical : ∀ D : RR.Divisor X.C₀, FaltingsHodgePerp N X D → faltingsHodgeDeg X D = 0 →
    (faltingsModuliPairing N X).pair D D = 0 → IsOfFinAddOrder (faltingsHodgeCls N X D)
  jacobian : ∀ (r : ℕ) (D' : Fin r → RR.Divisor X.C₀), (∀ i, FaltingsHodgePerp N X (D' i)) →
    (∀ i, faltingsHodgeDeg X (D' i) = 0) →
    LinearIndependent ℤ (fun i => faltingsHodgeCls N X (D' i)) →
    FaltingsHodgeNegDef (faltingsModuliPairing N X) D'

/-- H11 from the core. -/
theorem faltingsHodge_numTrivial_torsion_core (hcore : FaltingsTheorem4Core N X)
    (D : RR.Divisor X.C₀) (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) := by
  obtain ⟨hp, hd⟩ := faltingsHodge_numTrivial_perp N X D h
  exact hcore.radical D hp hd (h D)

/-- The sign part of 4(c) from the core. -/
theorem faltingsHodge_perp_nonpos_core (hcore : FaltingsTheorem4Core N X) (D : RR.Divisor X.C₀)
    (hdeg : faltingsHodgeDeg X D = 0) : (faltingsModuliPairing N X).pair D D ≤ 0 :=
  hcore.nonpos D hdeg

end Core

/-! ### The core on a surface with an off-`Θ` base point (Rev 8.6 citations) -/

section OnThetaCore

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (hgX : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]

local notation "μArX" => fun (w : InfinitePlace K) => arakelovMuAr X.C (InfinitePlace.embedding w)
  X.smooth X.geomIrred (hgX w)
local notation "hConX" w => complexRationalPoint_preconnected X.C₀ (InfinitePlace.embedding w)
  X.smooth X.geomIrred

/-- The `…_onTheta` rows of rr/FaltingsTheorem4OnTheta.lean give the core. -/
theorem faltingsTheorem4Core_onTheta (hA : N.A K X = μArX)
    (Γb : R08.FrcGagaCitation X.C X.regular X.dim X.smooth (N.P K X) (μArX) X.geomIrred)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (N.P K X w) (hgX w) (hConX w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, XSigmaPrincipalPairGenerated X.C w.embedding X.smooth
      (N.P K X w) X.geomIrred (hgX w) (hConX w) (p₀ w))
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T) (h07 : FaltingsHodgeNeronTate T)
    (hKM : FaltingsThetaConcreteWeil N X T
      (thetaHeight X.C X.regular X.dim X.smooth (N.P K X) X.geomIrred hgX p₀))
    (hShift : FaltingsThetaOffThetaShifts X) (hBase : FaltingsThetaOffThetaBase N X T) :
    FaltingsTheorem4Core N X where
  nonpos := faltingsHodge_index_nonpos_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM
    hShift hBase
  radical D hD hdeg h0 := (faltingsHodge_perp_square_zero_iff_onTheta N X hgX hA Γb p₀ hrep hAbel
    hpair T h05 h07 hKM hShift hBase D hD hdeg).mp h0
  jacobian _ D' hperp hdeg hli := faltingsHodge_jacobian_negDef N X (T.chiTheta 0)
    (T.chiTheta_h05 h05 0) (T.chiTheta_isometry 0)
    (chiTheta_h07_onTheta N X hgX hA Γb p₀ hrep hAbel hpair T h05 h07 hKM hShift hBase 0)
    D' hperp hdeg hli

end OnThetaCore

/-! ### (3) 4(d) from the core -/

section Signature

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v)


theorem faltingsHodge_theorem4d_minus_lower_core (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hsplit : FaltingsHodgeVerticalSplit N X F)
    (hcore : FaltingsTheorem4Core N X)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ e : Fin (faltingsHodgeMinusCount N X F S) → RR.Divisor X.C₀,
      FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨D', hperp, hdeg, hli⟩ := faltingsHodge_exists_jacobian_family N X F hsplit
  have horth : ∀ x i, (faltingsModuliPairing N X).pair (faltingsHodgeComp X F S x) (D' i) = 0 :=
    fun x i => hperp i x.2.1.1 ((F x.1.1).vertical x.2.1)
  have hc := faltingsHodge_negDef_sum (I := faltingsModuliPairing N X) (faltingsHodgeComp X F S) D'
    (faltingsHodge_comp_negDef N X F S) (hcore.jacobian _ D' hperp hdeg hli) horth
  let w : InfinitePlace K := Classical.arbitrary _
  have hw : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hK := faltingsHodge_canonical_degree N X hgen
  obtain ⟨t, ht⟩ := faltingsHodge_negDef_extend (I := faltingsModuliPairing N X) _ hc
    (frrCanonicalOmegaRel X.C X.regular X.dim)
    (fun t => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w t) ((w.mult : ℝ) * (2 * g - 2))
    (by nlinarith)
    (fun t x => by
      cases x with
      | inl x =>
        exact faltingsHodge_pair_vertical_infiniteFibre
          (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
            X.connected) _ ((F x.1.1).vertical x.2.1) w t
      | inr i =>
        change (faltingsModuliPairing N X).pair (D' i) _ = 0
        rw [faltingsHodge_fibre_pair, hdeg i, mul_zero])
    (fun t => by rw [faltingsHodge_fibre_pair, hK]; ring)
    (fun s t => ArakelovPairingSpec.actual_fibre_fibre X.C₀ X.regular X.dim X.smooth (N.P K X)
      (N.A K X) X.connected w w s t)
  have hcard : Fintype.card ((FaltingsHodgeCompIndex X F S ⊕
      Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕ Unit) =
      faltingsHodgeMinusCount N X F S := by
    rw [Fintype.card_sum, Fintype.card_sum, faltingsHodgeCompIndex_card, Fintype.card_fin,
      Fintype.card_unit]
    rfl
  exact ⟨_, faltingsHodge_negDef_equiv (Fintype.equivFinOfCardEq hcard).symm _ ht⟩


theorem faltingsHodge_theorem4d_minus_upper_core (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hsplit : FaltingsHodgeVerticalSplit N X F)
    (hcore : FaltingsTheorem4Core N X)
    (h12 : FaltingsHodgeMordellWeil N X)
    (hfd : ∀ v : HeightOneSpectrum (𝓞 K), ∃ c : ℝ, ∀ y : RR.Divisor X.C₀,
      (faltingsModuliPairing N X).pair (F v).fibre y = c * faltingsHodgeDeg X y)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
      (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) :
    ∀ e : Fin (faltingsHodgeMinusCount N X F S + 1) → RR.Divisor X.C₀,
      ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨D', hperp, hdeg, hli⟩ := faltingsHodge_exists_jacobian_family N X F hsplit
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  let w : InfinitePlace K := Classical.arbitrary _
  have hw : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_pos.ne'
  let b : (FaltingsHodgeCompIndex X F S ⊕ Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕
      Fin 2 → RR.Divisor X.C₀ :=
    Sum.elim (Sum.elim (faltingsHodgeComp X F S) D')
      ![frrCanonicalOmegaRel X.C X.regular X.dim, infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1]
  have hF1 : infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1 ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    faltingsHodgeNumSpan_base b (Sum.inr 1)
  have hKc : frrCanonicalOmegaRel X.C X.regular X.dim ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    faltingsHodgeNumSpan_base b (Sum.inr 0)
  have hD'W : ∀ i, D' i ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun i =>
    faltingsHodgeNumSpan_base b (Sum.inl (Sum.inr i))
  have hF1y : ∀ y, (faltingsModuliPairing N X).pair
      (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) y = w.mult * faltingsHodgeDeg X y := by
    intro y
    rw [(faltingsModuliPairing N X).symm, faltingsHodge_fibre_pair, one_mul]
  -- numerically proportional to F_w
  have hprop : ∀ (x : RR.Divisor X.C₀) (c : ℝ),
      (∀ y, (faltingsModuliPairing N X).pair x y = c * faltingsHodgeDeg X y) →
      x ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x c hx
    refine faltingsHodgeNumSpan_of_num b
      (fun _ : Unit => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) (fun _ => hF1)
      (fun _ => c / w.mult) x fun y => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, hF1y, hx]
    field_simp
  have hinf : ∀ r, includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro r
    refine hprop _ (archFibreMass r) fun y => ?_
    rw [(faltingsModuliPairing N X).symm]
    have h := ArakelovPairingSpec.pair_includeInfinite SA y r
    change (faltingsModuliPairing N X).pair _ _ = faltingsHodgeDeg X y * _ at h
    rw [h, mul_comm]
  have hfib : ∀ v, (F v).fibre ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    fun v => (hfd v).elim fun c hc => hprop _ c hc
  have hprime : ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal ≠ ⊥ →
      finitePrime (RR.Prime X.C₀) (InfinitePlace K) p ∈
        faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro p hp
    let v : HeightOneSpectrum (𝓞 K) := ⟨(X.C₀.f p.1).asIdeal, (X.C₀.f p.1).isPrime, hp⟩
    have hpc : p ∈ (F v).components := ((F v).mem_components p).mpr rfl
    by_cases hvS : v ∈ S ∧ p ∉ faltingsHodgeDrop X F v
    · exact faltingsHodgeNumSpan_base b (Sum.inl (Sum.inl ⟨⟨v, hvS.1⟩, ⟨⟨p, hpc⟩, hvS.2⟩⟩))
    · have hrest : ∀ c ∈ (F v).components.erase p,
          finitePrime (RR.Prime X.C₀) (InfinitePlace K) c ∈
            faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
        intro c hc
        obtain ⟨hcp, hcc⟩ := Finset.mem_erase.mp hc
        by_cases hv : v ∈ S
        · have hpd : p ∈ faltingsHodgeDrop X F v := by
            by_contra h; exact hvS ⟨hv, h⟩
          have hcd : c ∉ faltingsHodgeDrop X F v := by
            intro hcd
            unfold faltingsHodgeDrop at hpd hcd
            split_ifs at hpd hcd
            · exact hcp ((Finset.mem_singleton.mp hcd).trans (Finset.mem_singleton.mp hpd).symm)
            · simp at hpd
          exact faltingsHodgeNumSpan_base b (Sum.inl (Sum.inl ⟨⟨v, hv⟩, ⟨⟨c, hcc⟩, hcd⟩⟩))
        · exact absurd (hS v hv c p (((F v).mem_components c).mp hcc) rfl) hcp
      have hsplitF : ((F v).multiplicity p : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p =
          (F v).fibre - ∑ c ∈ (F v).components.erase p,
            ((F v).multiplicity c : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) c := by
        rw [faltingsHodge_fibre_eq_sum X F v, ← Finset.add_sum_erase _ _ hpc]
        abel
      refine faltingsHodgeNumSpan_of_zsmul b _ ((F v).multiplicity p : ℤ)
        (by exact_mod_cast ((F v).multiplicity_pos p hpc).ne') ?_
      rw [hsplitF]
      exact AddSubgroup.sub_mem _ (hfib v) (AddSubgroup.sum_mem _ fun c hc =>
        AddSubgroup.zsmul_mem _ (hrest c hc) _)
  have hprinc : ∀ f, RR.arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun f =>
    ⟨0, fun y => by
      rw [show (faltingsModuliPairing N X).pair _ y = 0 from
        RR.arakelovPrincipal_pair_eq_zero SA f (hM5b f) y]
      simp⟩
  have htriv : faltingsHodgeTrivialClasses N X ≤ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    by
    unfold faltingsHodgeTrivialClasses
    rw [AddSubgroup.closure_le]
    rintro x ((⟨f, rfl⟩ | hx) | ⟨r, rfl⟩)
    · exact hprinc f
    · refine (AddSubgroup.closure_le _).mpr ?_ hx
      rintro _ ⟨p, hp, rfl⟩
      exact hprime p hp
    · exact hinf r
  have hvsum : ∀ (T' : Finset (HeightOneSpectrum (𝓞 K))) (z : FaltingsHodgeVerticalIndex T' F → ℤ),
      ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 ∈
        faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun T' z =>
    AddSubgroup.sum_mem _ fun x _ => AddSubgroup.zsmul_mem _ (hprime _ ((F x.1.1).vertical x.2)) _
  -- the Jacobian part (H11, H12)
  have hJ : ∀ x' : RR.Divisor X.C₀, faltingsHodgeDeg X x' = 0 →
      x' ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x' hx'
    have hnot : ¬ LinearIndependent ℤ (Fin.cons (faltingsHodgeCls N X x')
        (fun i => faltingsHodgeCls N X (D' i)) :
          Fin (Module.finrank ℤ (FaltingsHodgePic0 N X) + 1) → FaltingsHodgePic0 N X) := by
      intro hli'
      have hc := hli'.cardinal_le_rank
      rw [Cardinal.mk_fin, ← Cardinal.cast_toNat_of_lt_aleph0 h12.2] at hc
      have : Module.finrank ℤ (FaltingsHodgePic0 N X) + 1 ≤
          Cardinal.toNat (Module.rank ℤ (FaltingsHodgePic0 N X)) := by exact_mod_cast hc
      have h' : Cardinal.toNat (Module.rank ℤ (FaltingsHodgePic0 N X)) =
          Module.finrank ℤ (FaltingsHodgePic0 N X) := rfl
      omega
    rw [Fintype.linearIndependent_iff] at hnot
    push_neg at hnot
    obtain ⟨gg, hgg, i0, hi0⟩ := hnot
    rw [Fin.sum_univ_succ] at hgg
    simp only [Fin.cons_zero, Fin.cons_succ] at hgg
    have hn : gg 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hgg
      rw [Fintype.linearIndependent_iff] at hli
      have := hli (fun i => gg i.succ) hgg
      apply hi0
      cases i0 using Fin.cases with
      | zero => exact h0
      | succ i => exact this i
    have hdsum := faltingsHodgeCls_sum N X D' (fun i => gg i.succ) hdeg
    have hx'' : gg 0 • x' + ∑ i, gg i.succ • D' i ∈ faltingsHodgeTrivialClasses N X := by
      have hd1 : faltingsHodgeDeg X (gg 0 • x') = 0 := by
        rw [faltingsHodgeDeg_zsmul, hx', mul_zero]
      have hd2 : faltingsHodgeDeg X (∑ i, gg i.succ • D' i) = 0 := by
        have h := map_sum (faltingsHodgeDegHom X) (fun i => gg i.succ • D' i) Finset.univ
        change faltingsHodgeDeg X _ = ∑ i, faltingsHodgeDeg X _ at h
        rw [h]
        exact Finset.sum_eq_zero fun i _ => by rw [faltingsHodgeDeg_zsmul, hdeg i, mul_zero]
      rw [← faltingsHodgeCls_eq_zero_iff N X _ (by rw [faltingsHodgeDeg_add, hd1, hd2, add_zero]),
        faltingsHodgeCls_add N X _ _ hd1 hd2, faltingsHodgeCls_zsmul N X _ hx', hdsum]
      exact hgg
    have hmem := htriv hx''
    have hsum : ∑ i, gg i.succ • D' i ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hD'W i) _
    refine faltingsHodgeNumSpan_of_zsmul b x' (gg 0) hn ?_
    have := AddSubgroup.sub_mem _ hmem hsum
    rwa [add_sub_cancel_right] at this
  -- every divisor
  have hall : ∀ x, x ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x
    obtain ⟨d, hd⟩ := faltingsHodgeDeg_int X x
    obtain ⟨δ, hδ⟩ := faltingsHodgeDeg_int X (frrCanonicalOmegaRel X.C X.regular X.dim)
    have hKdeg := faltingsHodge_canonical_degree N X hgen
    have hδ0 : δ ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hδ
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    set x0 := δ • x - d • frrCanonicalOmegaRel X.C X.regular X.dim with hx0
    have hdeg0 : faltingsHodgeDeg X x0 = 0 := by
      rw [hx0, faltingsHodgeDeg_sub, faltingsHodgeDeg_zsmul, faltingsHodgeDeg_zsmul, hd, hδ]
      ring
    obtain ⟨m, hm, T', z, hperp'⟩ := hsplit x0 hdeg0
    have hx' := hJ (m • x0 - ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1)
      (by rw [faltingsHodgeDeg_sub, faltingsHodgeDeg_nsmul, hdeg0, faltingsHodgeDeg_vertical_sum]
          ring)
    have hmx0 : (m : ℤ) • x0 ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
      have := AddSubgroup.add_mem _ hx' (hvsum T' z)
      rwa [sub_add_cancel, ← natCast_zsmul] at this
    have hx0W := faltingsHodgeNumSpan_of_zsmul b x0 m (by exact_mod_cast hm.ne') hmx0
    refine faltingsHodgeNumSpan_of_zsmul b x δ hδ0 ?_
    have := AddSubgroup.add_mem _ hx0W (AddSubgroup.zsmul_mem _ hKc d)
    rwa [hx0, sub_add_cancel] at this
  -- one plus sign gives a positive vector
  have hidx := hcore.nonpos
  obtain ⟨h, hh⟩ := (faltingsHodge_theorem4d_one_plus N X hidx hg hgen).1
  intro e he
  have hcard : Fintype.card ((FaltingsHodgeCompIndex X F S ⊕
      Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕ Fin 2) =
      faltingsHodgeMinusCount N X F S + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, faltingsHodgeCompIndex_card, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  exact faltingsHodge_no_negDef_of_numSpan b hall h hh _
    (faltingsHodge_negDef_equiv (Fintype.equivFinOfCardEq hcard) e he)


/-- **Theorem 4(d)** (p. 408) from the core (+ H12): one plus sign, exactly
`faltingsHodgeMinusCount` minus signs for the produced finite set `S` of reducible fibres. -/
theorem faltingsHodge_theorem4d_core (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hcore : FaltingsTheorem4Core N X) (h12 : FaltingsHodgeMordellWeil N X) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
        (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) ∧
      ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
        ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
          (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
            (faltingsModuliPairing N X).pair x y ^ 2) ∧
      (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
        FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
      ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) →
          RR.Divisor X.C₀,
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨S, hS⟩ := faltingsHodgeAlmostAllIrreducible X
  have hfd := faltingsHodgeFibreDegreeActual_holds N X
  have hsplit : FaltingsHodgeVerticalSplit N X (faltingsHodgeActualFibre X) :=
    faltingsHodgeVerticalSplit_of_fibreDegree N X _ hfd ⟨S, hS⟩
  exact ⟨S, hS, faltingsHodge_theorem4d_one_plus N X hcore.nonpos hg hgen,
    faltingsHodge_theorem4d_minus_lower_core N X _ hg hgen hsplit hcore S,
    faltingsHodge_theorem4d_minus_upper_core N X _ hg hgen hsplit hcore h12
      (fun v => ⟨_, hfd v⟩) (fun f => faltingsModuli_horizontalBalance_unconditional N X f) S hS⟩

end Signature

/-! ### (4) Torsion classes perpendicular to `V` are isotropic (index-free, no theta input) -/

section Isotropic

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)


/-- A divisor `x ⟂ V` of degree `0` is orthogonal to every trivial class (principal divisors are
numerically trivial, `x ⟂` vertical primes, `(x, Σ r_w F_w) = deg x · Σ ε_w r_w = 0`). -/
theorem pair_trivialClasses_eq_zero (x : RR.Divisor X.C₀) (hx : FaltingsHodgePerp N X x)
    (hdeg : faltingsHodgeDeg X x = 0) (z : RR.Divisor X.C₀)
    (hz : z ∈ faltingsHodgeTrivialClasses N X) : (faltingsModuliPairing N X).pair x z = 0 := by
  set I := faltingsModuliPairing N X
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  let φ : RR.Divisor X.C₀ →+ ℝ := AddMonoidHom.mk' (fun z => I.pair x z) (fun a b => I.add_right x a b)
  have hle : faltingsHodgeTrivialClasses N X ≤ φ.ker := by
    unfold faltingsHodgeTrivialClasses
    rw [AddSubgroup.closure_le]
    rintro y ((⟨f, rfl⟩ | hy) | ⟨r, rfl⟩)
    · change I.pair x _ = 0
      rw [I.symm]
      exact RR.arakelovPrincipal_pair_eq_zero SA f
        (faltingsModuli_horizontalBalance_unconditional N X f) x
    · refine (AddSubgroup.closure_le _).mpr ?_ hy
      rintro _ ⟨p, hp, rfl⟩
      change I.pair x _ = 0
      rw [I.symm]
      exact hx p hp
    · change I.pair x _ = 0
      have h := ArakelovPairingSpec.pair_includeInfinite SA x r
      change I.pair _ _ = faltingsHodgeDeg X x * _ at h
      rw [h, hdeg, zero_mul]
  exact hle hz

/-- **Theorem 4(c), the easy half of the radical, index-free**: `x ⟂ V`, `deg x = 0`, `O(x)` torsion
⇒ `(x, x) = 0`. -/
theorem pair_self_eq_zero_of_torsion (x : RR.Divisor X.C₀) (hx : FaltingsHodgePerp N X x)
    (hdeg : faltingsHodgeDeg X x = 0) (ht : IsOfFinAddOrder (faltingsHodgeCls N X x)) :
    (faltingsModuliPairing N X).pair x x = 0 := by
  obtain ⟨n, hn, hn0⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp ht
  have hmem : (n : ℤ) • x ∈ faltingsHodgeTrivialClasses N X := by
    rw [← faltingsHodgeCls_eq_zero_iff N X _ (by rw [faltingsHodgeDeg_zsmul, hdeg, mul_zero]),
      faltingsHodgeCls_zsmul N X _ hdeg, natCast_zsmul]
    exact hn0
  have h := pair_trivialClasses_eq_zero N X x hx hdeg _ hmem
  have hsm : (faltingsModuliPairing N X).pair x ((n : ℤ) • x) =
      (n : ℝ) * (faltingsModuliPairing N X).pair x x := by
    rw [(faltingsModuliPairing N X).symm, faltingsHodge_pair_zsmul_left]
    push_cast; ring
  rw [hsm] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

end Isotropic

/-! ### (5) Transfer of the core along a base change `X' → X` -/

section Transfer

variable {g : ℕ} (N : FaltingsModuliNormalization g)

/-- `(D, Σ_w F_w) = deg D · [L : ℚ]`. -/
theorem faltingsModuliPairing_includeInfinite_one {L : Type} [Field L] [NumberField L]
    (X : FaltingsModuliSurface L) (D : RR.Divisor X.C₀) :
    (faltingsModuliPairing N X).pair D
        (includeInfinite (RR.Prime X.C₀) (InfinitePlace L) (fun _ => (1 : ℝ))) =
      faltingsHodgeDeg X D * (Module.finrank ℚ L : ℝ) := by
  have h := ArakelovPairingSpec.pair_includeInfinite
    (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P L X) (N.A L X) X.connected)
    D (fun _ => (1 : ℝ))
  change (faltingsModuliPairing N X).pair _ _ = faltingsHodgeDeg X D * _ at h
  rw [h]
  congr 1
  unfold archFibreMass
  simp only [mul_one]
  exact_mod_cast NumberField.InfinitePlace.sum_mult_eq

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  (X : FaltingsModuliSurface K) (X' : FaltingsModuliSurface K')
  (pb : RR.Divisor X.C₀ →+ RR.Divisor X'.C₀)
  (hInf : ∀ r : InfinitePlace K → ℝ, pb (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r) =
    includeInfinite (RR.Prime X'.C₀) (InfinitePlace K') (fun w' => r (w'.comap (algebraMap K K'))))
  (hpair : ∀ D E : RR.Divisor X.C₀, (faltingsModuliPairing N X').pair (pb D) (pb E) =
    (Module.finrank K K' : ℝ) * (faltingsModuliPairing N X).pair D E)

include hInf hpair in
/-- **Degrees are preserved**: `deg (pb D)_{K'} = deg D_K`, from the pairing with `Σ_w F_w`
(`[K' : ℚ] = [K : ℚ]·[K' : K]`). -/
theorem faltingsHodgeDeg_pullback (D : RR.Divisor X.C₀) :
    faltingsHodgeDeg X' (pb D) = faltingsHodgeDeg X D := by
  have h := hpair D (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) (fun _ => (1 : ℝ)))
  have h1 : pb (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) (fun _ => (1 : ℝ))) =
      includeInfinite (RR.Prime X'.C₀) (InfinitePlace K') (fun _ => (1 : ℝ)) := hInf _
  rw [h1, faltingsModuliPairing_includeInfinite_one N X',
    faltingsModuliPairing_includeInfinite_one N X] at h
  have htow : (Module.finrank ℚ K' : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Module.finrank K K' : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K K').symm
  have hK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hd : (0 : ℝ) < Module.finrank K K' := faltingsArithBC_finrank_pos K K'
  rw [htow] at h
  have hne : (Module.finrank ℚ K : ℝ) * (Module.finrank K K' : ℝ) ≠ 0 := (mul_pos hK hd).ne'
  apply mul_right_cancel₀ hne
  rw [h]
  ring

include hInf hpair in
/-- **The transfer**: the core of Theorem 4 on `X'` gives it on `X`, along a pullback `pb` that
scales the pairing by `[K' : K]`, pulls `F_w` back to `Σ_{w' | w} F_{w'}`, preserves `⟂ V`, and
reflects torsion (norm: `N ∘ pb = [K' : K]`). -/
theorem faltingsTheorem4Core_of_baseChange
    (hperp : ∀ D, FaltingsHodgePerp N X D → FaltingsHodgePerp N X' (pb D))
    (htors : ∀ D, faltingsHodgeDeg X D = 0 → IsOfFinAddOrder (faltingsHodgeCls N X' (pb D)) →
      IsOfFinAddOrder (faltingsHodgeCls N X D))
    (hcore' : FaltingsTheorem4Core N X') : FaltingsTheorem4Core N X := by
  have hd : (0 : ℝ) < Module.finrank K K' := faltingsArithBC_finrank_pos K K'
  have hdeg := faltingsHodgeDeg_pullback N X X' pb hInf hpair
  refine ⟨fun D hD => ?_, fun D hD hdeg0 h0 => ?_, fun r D' hp hd0 hli => ?_⟩
  · have h := hcore'.nonpos (pb D) (by rw [hdeg, hD])
    rw [hpair] at h
    nlinarith
  · exact htors D hdeg0 (hcore'.radical (pb D) (hperp D hD) (by rw [hdeg, hdeg0])
      (by rw [hpair, h0, mul_zero]))
  · have hdeg' : ∀ i, faltingsHodgeDeg X' (pb (D' i)) = 0 := fun i => by rw [hdeg, hd0 i]
    have hli' : LinearIndependent ℤ (fun i => faltingsHodgeCls N X' (pb (D' i))) := by
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro c hc i
      have hsum : faltingsHodgeCls N X' (pb (∑ i, c i • D' i)) = 0 := by
        rw [map_sum]
        simp_rw [map_zsmul]
        rw [faltingsHodgeCls_sum N X' (fun i => pb (D' i)) c hdeg']
        exact hc
      have hdx : faltingsHodgeDeg X (∑ i, c i • D' i) = 0 := by
        have h := map_sum (faltingsHodgeDegHom X) (fun i => c i • D' i) Finset.univ
        change faltingsHodgeDeg X _ = ∑ i, faltingsHodgeDeg X _ at h
        rw [h]
        exact Finset.sum_eq_zero fun i _ => by rw [faltingsHodgeDeg_zsmul, hd0 i, mul_zero]
      have ht := htors _ hdx ((isOfFinAddOrder_iff_nsmul_eq_zero).mpr ⟨1, one_pos, by
        rw [hsum, smul_zero]⟩)
      obtain ⟨n, hn, hn0⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp ht
      rw [faltingsHodgeCls_sum N X D' c hd0] at hn0
      have := hli (fun i => (n : ℤ) * c i) (by
        rw [Finset.smul_sum] at hn0
        simpa [mul_smul, natCast_zsmul] using hn0) i
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn.ne')
    have hneg := hcore'.jacobian r (fun i => pb (D' i)) (fun i => hperp _ (hp i)) hdeg' hli'
    intro t ht
    have h := hneg t ht
    simp only [hpair] at h
    have heq : ∑ i, ∑ j, t i * t j * ((Module.finrank K K' : ℝ) *
        (faltingsModuliPairing N X).pair (D' i) (D' j)) = (Module.finrank K K' : ℝ) *
        ∑ i, ∑ j, t i * t j * (faltingsModuliPairing N X).pair (D' i) (D' j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq] at h
    by_contra hc
    push_neg at hc
    nlinarith

end Transfer

/-! ### (6) The citations -/

section Citations

/-- **`FaltingsResolvedBaseChangeOffTheta g N`** (named classical citation; the minimal extension of
`FaltingsArithmeticBaseChange` needed here). For every `X` of genus `g` there are a finite extension
`K'/K`, a regular semi-stable model `X'/O_{K'}` of `X_{K'}` (the minimal desingularization of
`X ×_{O_K} O_{K'}`), a morphism `π : X' → X` over `Spec O_{K'} → Spec O_K`, the pullback `pb = π^*`
of Arakelov divisors, and a `K'`-rational divisor `E₀` of degree `g − 1` OFF `Θ`
(`H⁰(X_{K'}, O(E₀)) = H¹ = 0`), such that: `X'` has genus `g`; `X'_{w'}(ℂ) ≅ X_w(ℂ)` (same genus);
`π^* F_w = Σ_{w' | w} F_{w'}`; `(π^*D, π^*E) = [K' : K]·(D, E)`; `D ⟂ V ⇒ π^*D ⟂ V'`;
`O(π^*D)` torsion ⇒ `O(D)` torsion. -/
def FaltingsResolvedBaseChangeOffTheta (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K')
      (X' : FaltingsModuliSurface K') (π : X'.C.X ⟶ X.C.X)
      (pb : RR.Divisor X.C₀ →+ RR.Divisor X'.C₀) (E₀ : RR.Divisor X'.C₀),
      π ≫ X.C₀.f = X'.C₀.f ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 K'))) ∧
      FaltingsModuliHasGenus N X' g ∧
      (∀ w' : InfinitePlace K', complexFibreAnalyticGenus X'.C₀ w'.embedding X'.smooth =
        complexFibreAnalyticGenus X.C₀ (w'.comap (algebraMap K K')).embedding X.smooth) ∧
      (∀ w' : InfinitePlace K', Nonempty (ComplexRationalPoint X'.C₀ w'.embedding ≃
        ComplexRationalPoint X.C₀ (w'.comap (algebraMap K K')).embedding)) ∧
      faltingsHodgeDeg X' E₀ = (g : ℝ) - 1 ∧ OffTheta X'.C X'.regular X'.dim E₀ ∧
      (∀ r : InfinitePlace K → ℝ, pb (includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r) =
        includeInfinite (RR.Prime X'.C₀) (InfinitePlace K')
          (fun w' => r (w'.comap (algebraMap K K')))) ∧
      (∀ D E : RR.Divisor X.C₀, (faltingsModuliPairing N X').pair (pb D) (pb E) =
        (Module.finrank K K' : ℝ) * (faltingsModuliPairing N X).pair D E) ∧
      (∀ D, FaltingsHodgePerp N X D → FaltingsHodgePerp N X' (pb D)) ∧
      (∀ D, faltingsHodgeDeg X D = 0 → IsOfFinAddOrder (faltingsHodgeCls N X' (pb D)) →
        IsOfFinAddOrder (faltingsHodgeCls N X D))

/-- The base-change citation with the new field (one citation, as in rr/FaltingsArithmeticBaseChange.lean). -/
structure FaltingsArithmeticBaseChangeResolved (g : ℕ) (N : FaltingsModuliNormalization g) :
    Prop where
  toArithmeticBaseChange : FaltingsArithmeticBaseChange g N
  resolvedOffTheta : FaltingsResolvedBaseChangeOffTheta g N

/-- **Theorem 4's Rev 8.6 citations on every surface with a degree-`(g−1)` divisor `E₀` off `Θ`**:
GAGA `Γb`, base points with Jacobi inversion, Abel, pair generation, and a theta datum `T` with H05,
H07, `FaltingsThetaConcreteWeil` whose `P` contains `O(E₀)`. Quantified over all surfaces because
it is applied to the base-changed `X'`; restricted to surfaces with such an `E₀` because H05 (and
`FaltingsThetaOffThetaBase`) are unsatisfiable otherwise. -/
def FaltingsTheorem4OnThetaInputsAll (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∀ (K' : Type) [Field K'] [NumberField K'] (X' : FaltingsModuliSurface K')
    (hgX' : ∀ w : InfinitePlace K', 0 < complexFibreAnalyticGenus X'.C₀ w.embedding X'.smooth)
    [∀ w : InfinitePlace K', ConnectedSpace (ComplexRationalPoint X'.C₀ w.embedding)],
    FaltingsModuliHasGenus N X' g → ∀ E₀ : RR.Divisor X'.C₀,
    faltingsHodgeDeg X' E₀ = (g : ℝ) - 1 → OffTheta X'.C X'.regular X'.dim E₀ →
    ∃ (_ : R08.FrcGagaCitation X'.C X'.regular X'.dim X'.smooth (N.P K' X')
        (fun w => arakelovMuAr X'.C w.embedding X'.smooth X'.geomIrred (hgX' w)) X'.geomIrred)
      (p₀ : ∀ w : InfinitePlace K', ComplexRationalPoint X'.C₀ w.embedding),
      (∀ w : InfinitePlace K', XSigmaJacobiRepresentationDiv X'.C w.embedding X'.smooth
        (N.P K' X' w) X'.geomIrred (hgX' w)
        (complexRationalPoint_preconnected X'.C₀ w.embedding X'.smooth X'.geomIrred) (p₀ w)) ∧
      (∀ w : InfinitePlace K', XSigmaAbelPrincipal X'.C w.embedding X'.smooth (N.P K' X' w)
        (hgX' w) (complexRationalPoint_preconnected X'.C₀ w.embedding X'.smooth X'.geomIrred)
        (p₀ w)) ∧
      (∀ w : InfinitePlace K', XSigmaPrincipalPairGenerated X'.C w.embedding X'.smooth
        (N.P K' X' w) X'.geomIrred (hgX' w)
        (complexRationalPoint_preconnected X'.C₀ w.embedding X'.smooth X'.geomIrred) (p₀ w)) ∧
      ∃ T : FaltingsHodgeThetaData N X', FaltingsHodgeH05 T ∧ FaltingsHodgeNeronTate T ∧
        FaltingsThetaConcreteWeil N X' T
          (thetaHeight X'.C X'.regular X'.dim X'.smooth (N.P K' X') X'.geomIrred hgX' p₀) ∧
        T.InP E₀

/-- The paper's normalization `A = μ_Ar` on every surface of positive genus. -/
def FaltingsNormalizationMuArAll {g : ℕ} (N : FaltingsModuliNormalization g) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (hgX : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth),
    N.A K X = fun w => arakelovMuAr X.C w.embedding X.smooth X.geomIrred (hgX w)

/-- `FaltingsThetaOffThetaShifts` (classical, Rev 8.6) on every surface. -/
def FaltingsThetaOffThetaShiftsAll : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsThetaOffThetaShifts X

end Citations

/-! ### (7) Final theorems without the index restriction (and without `FaltingsThetaOffThetaBase`) -/

section Final

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (hgX : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
  [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]

include hgX in
/-- The core of Theorem 4 on `X`, for every `X` of genus `g` (no index or off-`Θ` hypothesis). -/
theorem faltingsTheorem4Core_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll) :
    FaltingsTheorem4Core N X := by
  obtain ⟨K', _, _, _, X', -, pb, E₀, -, hgen', hgenus, hpts, hE₀, hoff, hInf, hpair, hperp,
    htors⟩ := hBC K X hgen
  have hgX' : ∀ w' : InfinitePlace K', 0 < complexFibreAnalyticGenus X'.C₀ w'.embedding X'.smooth :=
    fun w' => by rw [hgenus w']; exact hgX _
  haveI : ∀ w' : InfinitePlace K', ConnectedSpace (ComplexRationalPoint X'.C₀ w'.embedding) :=
    fun w' => { toPreconnectedSpace := X'.connected w',
                toNonempty := (hpts w').elim fun e => ⟨e.symm (Classical.arbitrary _)⟩ }
  obtain ⟨Γb, p₀, hrep, hAbel, hpr, T, h05, h07, hKM, hInP⟩ := hT4 K' X' hgX' hgen' E₀ hE₀ hoff
  exact faltingsTheorem4Core_of_baseChange N X X' pb hInf hpair hperp htors
    (faltingsTheorem4Core_onTheta N X' hgX' (hA K' X' hgX') Γb p₀ hrep hAbel hpr T h05 h07 hKM
      (hShift K' X') ⟨E₀, hE₀, hInP, hoff⟩)

include hgX in
/-- **Theorem 4, last assertion** (p. 408), every `X` of genus `g`: `deg D = 0 ⇒ (D, D) ≤ 0`. -/
theorem faltingsHodge_index_nonpos_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll) :
    FaltingsHodgeIndexNonpos N X :=
  (faltingsTheorem4Core_index N X hgX hgen hBC hT4 hA hShift).nonpos

include hgX in
/-- **Theorem 4(c), radical** (p. 408–409), every `X` of genus `g`: for `D ⟂ V`, `deg D = 0`,
`(D, D) = 0` iff `O(D)` is torsion in `Pic⁰(X_K)`. -/
theorem faltingsHodge_perp_square_zero_iff_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll)
    (D : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D) (hdeg : faltingsHodgeDeg X D = 0) :
    (faltingsModuliPairing N X).pair D D = 0 ↔ IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  ⟨(faltingsTheorem4Core_index N X hgX hgen hBC hT4 hA hShift).radical D hD hdeg,
    pair_self_eq_zero_of_torsion N X D hD hdeg⟩

include hgX in
/-- **H11**, every `X` of genus `g`: a numerically trivial divisor has torsion class. -/
theorem faltingsHodge_numTrivial_torsion_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll)
    (D : RR.Divisor X.C₀) (h : ∀ y, (faltingsModuliPairing N X).pair D y = 0) :
    IsOfFinAddOrder (faltingsHodgeCls N X D) :=
  faltingsHodge_numTrivial_torsion_core N X (faltingsTheorem4Core_index N X hgX hgen hBC hT4 hA
    hShift) D h

include hgX in
/-- **Theorem 4(c), Gram form**, every `X` of genus `g`: divisors `D'_i ⟂ V` of degree 0 with
ℤ-independent classes in `Pic⁰(X_K)` have a negative definite Gram matrix. -/
theorem faltingsHodge_jacobian_negDef_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll)
    {r : ℕ} (D' : Fin r → RR.Divisor X.C₀) (hperp : ∀ i, FaltingsHodgePerp N X (D' i))
    (hdeg : ∀ i, faltingsHodgeDeg X (D' i) = 0)
    (hli : LinearIndependent ℤ (fun i => faltingsHodgeCls N X (D' i))) :
    FaltingsHodgeNegDef (faltingsModuliPairing N X) D' :=
  (faltingsTheorem4Core_index N X hgX hgen hBC hT4 hA hShift).jacobian r D' hperp hdeg hli

include hgX in
/-- **Faltings 1984, Theorem 4(d)** (p. 408), every `X` of genus `g ≥ 2` (+ H12): one plus sign and
exactly `faltingsHodgeMinusCount` minus signs, `S` the produced set of reducible fibres. -/
theorem faltingsHodge_theorem4d_index (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll)
    (h12 : FaltingsHodgeMordellWeil N X) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
        (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) ∧
      ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
        ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
          (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
            (faltingsModuliPairing N X).pair x y ^ 2) ∧
      (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
        FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
      ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) →
          RR.Divisor X.C₀,
        ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e :=
  faltingsHodge_theorem4d_core N X hg hgen
    (faltingsTheorem4Core_index N X hgX hgen hBC hT4 hA hShift) h12


include hgX in
/-- **Faltings 1984, Theorem 4(c)** (p. 408–409), every `X` of genus `g`, with the Néron–Tate height
read over the extension: there are `K'/K`, the model `X'`, the pullback `pb` (pairing scaled by
`[K' : K]`) and a theta datum `T'` on `X'` satisfying H05, H07 and the off-`Θ` base (so `T'.neronTate`
is pinned on `X'` by the `…_onTheta` rows), such that for `D ⟂ V`, `deg D = 0`:
`(D, D) = −2[K:ℚ]·ĥ_{K'}(O(π^*D))`. (`ĥ_{K'} ∘ π^*` is the Néron–Tate height of `Jac(X_K)(K)`:
`ĥ` is invariant under field extension. A theta datum ON `X` cannot be pinned when the index does
not divide `g − 1`, see `not_faltingsHodgeH05_of_index`.) -/
theorem faltingsHodge_theorem4c_index (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsResolvedBaseChangeOffTheta g N) (hT4 : FaltingsTheorem4OnThetaInputsAll g N)
    (hA : FaltingsNormalizationMuArAll N) (hShift : FaltingsThetaOffThetaShiftsAll) :
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K')
      (X' : FaltingsModuliSurface K') (pb : RR.Divisor X.C₀ →+ RR.Divisor X'.C₀)
      (T' : FaltingsHodgeThetaData N X'),
      FaltingsHodgeH05 T' ∧ FaltingsHodgeNeronTate T' ∧ FaltingsThetaOffThetaBase N X' T' ∧
      (∀ D E : RR.Divisor X.C₀, (faltingsModuliPairing N X').pair (pb D) (pb E) =
        (Module.finrank K K' : ℝ) * (faltingsModuliPairing N X).pair D E) ∧
      ∀ D : RR.Divisor X.C₀, FaltingsHodgePerp N X D → faltingsHodgeDeg X D = 0 →
        (faltingsModuliPairing N X).pair D D =
          -2 * (Module.finrank ℚ K : ℝ) * T'.neronTate (faltingsHodgeCls N X' (pb D)) := by
  obtain ⟨K', _, _, _, X', -, pb, E₀, -, hgen', hgenus, hpts, hE₀, hoff, hInf, hpair, hperp,
    -⟩ := hBC K X hgen
  have hgX' : ∀ w' : InfinitePlace K', 0 < complexFibreAnalyticGenus X'.C₀ w'.embedding X'.smooth :=
    fun w' => by rw [hgenus w']; exact hgX _
  haveI : ∀ w' : InfinitePlace K', ConnectedSpace (ComplexRationalPoint X'.C₀ w'.embedding) :=
    fun w' => { toPreconnectedSpace := X'.connected w',
                toNonempty := (hpts w').elim fun e => ⟨e.symm (Classical.arbitrary _)⟩ }
  obtain ⟨Γb, p₀, hrep, hAbel, hpr, T, h05, h07, hKM, hInP⟩ := hT4 K' X' hgX' hgen' E₀ hE₀ hoff
  have hBase : FaltingsThetaOffThetaBase N X' T := ⟨E₀, hE₀, hInP, hoff⟩
  refine ⟨K', inferInstance, inferInstance, inferInstance, X', pb, T, h05, h07, hBase, hpair,
    fun D hD hdeg => ?_⟩
  have hdeg' := faltingsHodgeDeg_pullback N X X' pb hInf hpair D
  have h4c := faltingsHodge_theorem4c_onTheta N X' hgX' (hA K' X' hgX') Γb p₀ hrep hAbel hpr T h05
    h07 hKM (hShift K' X') hBase (pb D) (hperp D hD) (by rw [hdeg', hdeg])
  rw [hpair] at h4c
  have htow : (Module.finrank ℚ K' : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Module.finrank K K' : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K K').symm
  have hd : (0 : ℝ) < Module.finrank K K' := faltingsArithBC_finrank_pos K K'
  rw [htow] at h4c
  apply mul_left_cancel₀ hd.ne'
  rw [h4c]
  ring

end Final

end ArithCoh.Faltings.Theta4Index

#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodgeH05_exists_degree
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodgeH05_index_dvd
#print axioms ArithCoh.Faltings.Theta4Index.not_faltingsHodgeH05_of_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsThetaOffThetaBase_exists
#print axioms ArithCoh.Faltings.Theta4Index.faltingsTheorem5ThetaInputsAll_forces_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsTheorem4Core_onTheta
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_theorem4d_minus_lower_core
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_theorem4d_minus_upper_core
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_theorem4d_core
#print axioms ArithCoh.Faltings.Theta4Index.pair_trivialClasses_eq_zero
#print axioms ArithCoh.Faltings.Theta4Index.pair_self_eq_zero_of_torsion
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodgeDeg_pullback
#print axioms ArithCoh.Faltings.Theta4Index.faltingsTheorem4Core_of_baseChange
#print axioms ArithCoh.Faltings.Theta4Index.faltingsTheorem4Core_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_index_nonpos_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_perp_square_zero_iff_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_numTrivial_torsion_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_jacobian_negDef_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_theorem4d_index
#print axioms ArithCoh.Faltings.Theta4Index.faltingsHodge_theorem4c_index
