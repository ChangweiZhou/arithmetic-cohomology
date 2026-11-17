import FaltingsRRCorollaryClosed
import FaltingsPrincipalIsoGerm
import FaltingsHodgeTheorem4Closed
import RequestProject.Zhang.Theorem21
import RequestProject.Zhang.SmoothMetricsFibre

/-!
# Zhang's deductions on the Deligne branch's actual Faltings pairing

This module instantiates the `ℤ`-module deductions (AdditiveDeductions.lean,
SmoothMetrics.lean, Theorem21.lean) on the built Arakelov pairing
`actualRRIntersection` (any smooth area density `A`) and on
`faltingsModuliPairing`, using the branch's theorems:

* principal divisors are orthogonal to everything, unconditionally
  (`arakelovPrincipal_pair_eq_zero_unconditional`, rr/FaltingsPrincipalIsoGerm.lean);
* Faltings's Corollary to Theorem 3 for an arbitrary density `A`
  (`faltingsRRCorollary_closed_of_lowerBound`, rr/FaltingsRRCorollaryClosed.lean),
  with its named inputs: the GAGA citation `Γb`, `FaltingsGagaSectionDictionary`,
  `FaltingsGagaRealGram`, the normalization `μ_w(X_w) = 1`, positive genus, and
  the Theorem-2 lower bound `hlowSys`;
* Faltings's Hodge index (`faltingsHodge_index_nonpos_closed`,
  rr/FaltingsHodgeTheorem4Closed.lean) with its inputs `T`, H05, H06, H07.

Main results:

* **`faltings_effectivity`**: the Corollary in the shape used by Zhang
  (`D² > 0`, `deg D > 0` ⇒ some `nD + div̂ f` positive with `n > 0`).
* **`faltings_selfIntersection_nonneg`** — Zhang §8, `L'·L' ≥ 0`, on the
  actual pairing for a nef `L'` (positive on every prime divisor and of
  nonnegative degree: the Jensen-form effectivity suffices because `L'` is
  admissible, so `L'·F_w = ε_w deg L' ≥ 0`).
* **`faltings_smooth_hodge_index`**, **`faltings_smooth_hodge_index_eq_zero_iff`**
  — Zhang's Theorem 7.1 for smooth metrics on `faltingsModuliPairing`,
  conditional on `T`, H05–H07 exactly as Faltings's Hodge index on the branch.
* **`zhang_theorem_2_1_jensen`** — Zhang's Theorem 2.1 in Faltings's Jensen
  form for a smooth metric whose curvature is `deg · μ_A` (i.e. `A = c₁(h)/deg`).

Not instantiated: Theorem 6.3 (`zhang_successive_minima`). Its upper-bound
input needs Zhang's *sup-norm* small sections (`‖s‖_sup ≤ 1`) to bound the
height of individual points; Faltings's Corollary only gives the Jensen form
`∫ log ‖s‖ dμ ≤ 0`, and passing between them is the Gillet–Soulé/Zhang
`L²`-to-sup comparison (not on the branch).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.RelativeCanonical ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08 ArithCoh.Faltings.Zeta ArithCoh.Faltings.Theorem2

section Corollary

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance zhangFaltingsTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
local instance zhangFaltingsMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))


/-- The actual Arakelov pairing for the density `A`. -/
abbrev zhangPairing : AdditiveIntersection (RR.Divisor C.toProjectiveFlatRelativeCurve) :=
  actualRRIntersection C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)

/-- The generic degree `deg D_K` as an additive map on Arakelov divisors. -/
def zhangDeg : RR.Divisor C.toProjectiveFlatRelativeCurve →+ ℝ :=
  (faltingsZetaDegreeHom C.toProjectiveFlatRelativeCurve hregular hdim).comp (AddMonoidHom.fst _ _)

theorem zhangDeg_apply (D : RR.Divisor C.toProjectiveFlatRelativeCurve) :
    zhangDeg C hregular hdim D = faltingsZetaDegree C.toProjectiveFlatRelativeCurve hregular hdim D.1 := rfl

/-- The fibre divisors `Σ_w c_w F_w` as an additive map. -/
def zhangFibre : (InfinitePlace K → ℝ) →+ RR.Divisor C.toProjectiveFlatRelativeCurve where
  toFun c := includeInfinite (RR.Prime C.toProjectiveFlatRelativeCurve) (InfinitePlace K) c
  map_zero' := rfl
  map_add' c d := by
    simp only [includeInfinite, Prod.mk_add_mk, add_zero]

theorem zhangDeg_fibre (c : InfinitePlace K → ℝ) :
    zhangDeg C hregular hdim (zhangFibre (K := K) C c) = 0 := by
  rw [zhangDeg_apply]
  change faltingsZetaDegree C.toProjectiveFlatRelativeCurve hregular hdim 0 = 0
  simp [faltingsZetaDegree, finiteGenericDegree]

theorem zhangPairing_fibre (D : RR.Divisor C.toProjectiveFlatRelativeCurve) (c : InfinitePlace K → ℝ) :
    (zhangPairing C hregular hdim hSmooth P A hGI).pair D (zhangFibre (K := K) C c) =
      zhangDeg C hregular hdim D * ∑ w, (w.mult : ℝ) * c w := by
  unfold zhangPairing actualRRIntersection
  exact arakelovInfinityExtension_pair_fibre _ _ D c

/-- **Principal divisors are orthogonal to every divisor** (unconditional on
the branch). -/
theorem zhangPairing_principal (L : RR.Divisor C.toProjectiveFlatRelativeCurve) (f : C.X.functionFieldˣ) :
    (zhangPairing C hregular hdim hSmooth P A hGI).pair L
      (RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular hSmooth P A f) = 0 := by
  rw [AdditiveIntersection.symm]
  exact arakelovPrincipal_pair_eq_zero_unconditional C hregular hdim hSmooth P A
    (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)
    (ArakelovPairingSpec.actual C.toProjectiveFlatRelativeCurve hregular hdim hSmooth P A (fun w => complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)) f L

variable [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]

/-- **Faltings's Corollary to Theorem 3, in Zhang's shape**, for any smooth
area density `A`: a divisor with `D² > 0` and `deg D > 0` has a positive
multiple which is positive up to an Arakelov principal divisor. Inputs: those
of `faltingsRRCorollary_closed_of_lowerBound`. -/
theorem faltings_effectivity (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w Set.univ = 1)
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ),
      (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).IsSystem ν → ∃ c : ℝ, 0 < c ∧
          ∀ E : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding,
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).L E) = 0 →
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).Ω E) = 0 → c ≤ ν E)
    (D : RR.Divisor C.toProjectiveFlatRelativeCurve) (hD : 0 < (zhangPairing C hregular hdim hSmooth P A hGI).pair D D)
    (hDdeg : 0 < zhangDeg C hregular hdim D) :
    ∃ n : ℕ, 0 < n ∧ ∃ g ∈ Set.range (RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular hSmooth P A),
      n • D + g ∈ {E : RR.Divisor C.toProjectiveFlatRelativeCurve | FaltingsArakelovPositive E} := by
  obtain ⟨n₀, hn₀⟩ := faltingsRRCorollary_closed_of_lowerBound Γb D hDdeg hμ1 hD hg hdict hreal
    hlowSys
  obtain ⟨f, hf⟩ := hn₀ (max n₀ 1) (le_max_left _ _)
  exact ⟨max n₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), _, ⟨f, rfl⟩, hf⟩

/-- **Zhang, §8, `L'·L' ≥ 0`, on the actual Faltings pairing.** Let `L'` be
nef (`L'·p ≥ 0` for every prime divisor `p`) of nonnegative degree, `M` with
`M² > 0`, `deg M > 0` and `L'·M ≥ 0`. Then `L'² ≥ 0`, given the inputs of
Faltings's Corollary (`faltings_effectivity`). -/
theorem faltings_selfIntersection_nonneg (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w Set.univ = 1)
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ),
      (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).IsSystem ν → ∃ c : ℝ, 0 < c ∧
          ∀ E : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding,
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).L E) = 0 →
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).Ω E) = 0 → c ≤ ν E)
    (L M : RR.Divisor C.toProjectiveFlatRelativeCurve)
    (hprime : ∀ p, 0 ≤ (zhangPairing C hregular hdim hSmooth P A hGI).pair L
      (finitePrime (RR.Prime C.toProjectiveFlatRelativeCurve) (InfinitePlace K) p))
    (hLdeg : 0 ≤ zhangDeg C hregular hdim L) (hMdeg : 0 < zhangDeg C hregular hdim M)
    (hMM : 0 < (zhangPairing C hregular hdim hSmooth P A hGI).pair M M)
    (hLM : 0 ≤ (zhangPairing C hregular hdim hSmooth P A hGI).pair L M) :
    0 ≤ (zhangPairing C hregular hdim hSmooth P A hGI).pair L L := by
  have hnef : ArakelovNef (zhangPairing C hregular hdim hSmooth P A hGI) L :=
    arakelovNef_of_generators _ _ L hprime hLdeg
  refine additive_selfIntersection_nonneg_of_effectivity _ (zhangDeg C hregular hdim)
    {E : RR.Divisor C.toProjectiveFlatRelativeCurve | FaltingsArakelovPositive E}
    (Set.range (RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular hSmooth P A)) L M
    (fun E hE => hnef E hE) ?_ ?_ hLdeg hMdeg hMM hLM
  · rintro _ ⟨f, rfl⟩
    exact zhangPairing_principal C hregular hdim hSmooth P A hGI L f
  · intro D' hD' hdeg
    exact faltings_effectivity C hregular hdim hSmooth P A hGI Γb hμ1 hg hdict hreal hlowSys
      D' hD' hdeg

/-- `μ_w(X_w) = 1` makes the averaging well defined. -/
theorem zhang_hvol_of_hμ1 (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w Set.univ = 1)
    (w : InfinitePlace K) :
    (smoothFibreMeasure C.toProjectiveFlatRelativeCurve hSmooth P A w).real Set.univ ≠ 0 := by
  have h := hμ1 w
  change (smoothFibreMeasure C.toProjectiveFlatRelativeCurve hSmooth P A w) Set.univ = 1 at h
  rw [Measure.real, h]
  simp

/-- **Zhang, Theorem 2.1, in Faltings's Jensen form, for a smooth metric of
curvature `deg · μ_A`.** Let `(D, f)` be a smooth hermitian line bundle on
the arithmetic surface, presented as the `A`-admissible metric on `O(D)`
times `e^{-f}`, whose curvature is `deg D · μ_A` (`hflat`, equivalently
`E_w(f_w, φ) = 0` for all `φ`, see `curvature_admissible_iff`; this is the
choice `A = c₁(h)/deg` for a positively curved `h`). If `deg D > 0` and
`(D, f)² > 0`, then for the admissible model `D' = D + Σ_w (⨍ f_w) F_w` of
`(D, f)` some `n D' + div̂ g` (`n > 0`) is positive: `L̄^{⊗ n}` has a section
with effective divisor and `∫ log ‖s‖_w dμ_A ≤ 0` at every place.

Inputs: those of Faltings's Corollary at the density `A`
(`faltings_effectivity`). The density `A = c₁(h)/deg` of a positively curved
smooth metric `h` exists on the atlas of `O_X` (`curvatureAreaDensity`,
AreaDensityTransportFibre.lean), and the weak Green equation behind
`twistCurvature` is proved (`admissible_logNorm_weak_identity`). Still open:
the normalization `μ_A(X_w) = 1` for `A = c₁(h)/deg` (Gauss–Bonnet
`∫ c₁(h) = deg`) and the identification of a given `h` with `e^{-f} h_A`
with `f` flat, which needs `log ‖1_D‖_h + Σ n_q g_A(·, q)` to extend smoothly
across the points of `D` (a removable-singularity statement). -/
theorem zhang_theorem_2_1_jensen (Γb : FrcGagaCitation C hregular hdim hSmooth P A hGI)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w Set.univ = 1)
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve w.embedding hSmooth)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (hlowSys : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ),
      (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).IsSystem ν → ∃ c : ℝ, 0 < c ∧
          ∀ E : ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding,
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).L E) = 0 →
            Module.finrank ℂ ((xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth
              (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)).Ω E) = 0 → c ≤ ν E)
    (κ : ℝ) (x : SmoothArakelovDivisor (RR.Divisor C.toProjectiveFlatRelativeCurve) (SmoothTwist C.toProjectiveFlatRelativeCurve hSmooth))
    (hflat : ∀ w φ, smoothFibreEnergy C.toProjectiveFlatRelativeCurve hSmooth P w (x.2 w) φ = 0)
    (hdeg : 0 < zhangDeg C hregular hdim x.1)
    (hsq : 0 < (smoothPairing (zhangPairing C hregular hdim hSmooth P A hGI)
      (zhangDeg C hregular hdim) (fun w : InfinitePlace K => (w.mult : ℝ)) κ
      (smoothFibreCalculus C.toProjectiveFlatRelativeCurve hSmooth P A
        (zhang_hvol_of_hμ1 C hSmooth P A hμ1))).pair x x) :
    ∃ n : ℕ, 0 < n ∧ ∃ g ∈ Set.range (RR.arakelovPrincipal C.toProjectiveFlatRelativeCurve hregular hSmooth P A),
      n • (x.1 + zhangFibre (K := K) C
        (fun w => smoothFibreAvg C.toProjectiveFlatRelativeCurve hSmooth P A w (x.2 w))) + g ∈
        {E : RR.Divisor C.toProjectiveFlatRelativeCurve | FaltingsArakelovPositive E} :=
  zhang_theorem_2_1_jensen_of_effectivity (zhangPairing C hregular hdim hSmooth P A hGI)
    (zhangDeg C hregular hdim) (fun w : InfinitePlace K => (w.mult : ℝ)) κ
    (smoothFibreCalculus C.toProjectiveFlatRelativeCurve hSmooth P A (zhang_hvol_of_hμ1 C hSmooth P A hμ1))
    (zhangFibre (K := K) C) (zhangDeg_fibre C hregular hdim)
    (zhangPairing_fibre C hregular hdim hSmooth P A hGI) _ _
    (faltings_effectivity C hregular hdim hSmooth P A hGI Γb hμ1 hg hdict hreal hlowSys)
    x hflat hdeg hsq

end Corollary

section Hodge

open ArithCoh.Faltings.Noether ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance zhangHodgeTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding
local instance zhangHodgeMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  borel (ComplexRationalPoint X.C₀ w.embedding)

/-- Zhang's smooth hermitian line bundles on the moduli surface `X`: an
Arakelov divisor (admissible for `N.A K X`) and a smooth twist at each
infinite place. -/
abbrev ZhangSmoothBundle : Type :=
  SmoothArakelovDivisor (RR.Divisor X.C₀) (SmoothTwist X.C₀ X.smooth)

/-- Zhang's smooth pairing on `X`: Faltings's pairing extended by
`Σ_w ε_w (deg E ⨍ f_w + deg D ⨍ g_w − κ E_w(f_w, g_w))`. -/
abbrev zhangSmoothPairing (κ : ℝ)
    (hvol : ∀ w, (smoothFibreMeasure X.C₀ X.smooth (N.P K X) (N.A K X) w).real Set.univ ≠ 0) :
    AdditiveIntersection (ZhangSmoothBundle X) :=
  smoothPairing (faltingsModuliPairing N X) (faltingsHodgeDegHom X)
    (fun w : InfinitePlace K => (w.mult : ℝ)) κ
    (smoothFibreCalculus X.C₀ X.smooth (N.P K X) (N.A K X) hvol)

/-- **Zhang, Theorem 7.1 for smooth metrics** (sign): on the moduli surface,
a smooth hermitian line bundle `(D, f)` with `deg D_K = 0` has
`(D, f)² ≤ 0`. Conditional on Faltings's Hodge index inputs `T`, H05, H06,
H07 (as `faltingsHodge_index_nonpos_closed`); the smooth part is the proved
`∫ |∂̄ f|² ≥ 0`. -/
theorem faltings_smooth_hodge_index (κ : ℝ) (hκ : 0 ≤ κ)
    (hvol : ∀ w, (smoothFibreMeasure X.C₀ X.smooth (N.P K X) (N.A K X) w).real Set.univ ≠ 0)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (x : ZhangSmoothBundle X) (hdeg : faltingsHodgeDeg X x.1 = 0) :
    (zhangSmoothPairing N X κ hvol).pair x x ≤ 0 :=
  smooth_hodge_index _ _ _ κ _ (fun _ => Nat.cast_nonneg _) hκ
    (fun D hD => faltingsHodge_index_nonpos_closed N X T h05 h06 h07 D hD) x hdeg

/-- **Zhang, Theorem 7.1 for smooth metrics** (equality): with `κ > 0`,
`(D, f)² = 0` iff `D² = 0` and every twist `f_w` is constant (the fibres
are connected). Same inputs as `faltings_smooth_hodge_index`. -/
theorem faltings_smooth_hodge_index_eq_zero_iff (κ : ℝ) (hκ : 0 < κ)
    (hvol : ∀ w, (smoothFibreMeasure X.C₀ X.smooth (N.P K X) (N.A K X) w).real Set.univ ≠ 0)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (x : ZhangSmoothBundle X) (hdeg : faltingsHodgeDeg X x.1 = 0) :
    (zhangSmoothPairing N X κ hvol).pair x x = 0 ↔
      (faltingsModuliPairing N X).pair x.1 x.1 = 0 ∧
        ∀ w, ∃ c : ℂ, x.2 w = complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth c := by
  rw [smooth_hodge_index_eq_zero_iff _ _ _ κ _ (fun w => by exact_mod_cast w.mult_pos) hκ
    (fun D hD => faltingsHodge_index_nonpos_closed N X T h05 h06 h07 D hD) x hdeg]
  refine and_congr Iff.rfl (forall_congr' fun w => ?_)
  exact smoothFibreEnergy_self_eq_zero_iff X.C₀ X.smooth (N.P K X) w (X.connected w) (x.2 w)

/-- **Zhang, Theorem 7.1 (Faltings–Hriljac) for smooth metrics, explicit
form.** For `D ⟂` every vertical prime with `deg D_K = 0`,
`(D, f)² = −2[K:ℚ] ĥ(cls D) − κ Σ_w ε_w E_w(f_w, f_w)`
(Faltings's Theorem 4(c) for the admissible part, the energy for the twist),
and `(D, f)² = 0` iff `cls D` is torsion and every `f_w` is constant.
Inputs: `T`, H05, H06, H07 as in `faltingsHodge_theorem4c`. -/
theorem faltings_hriljac_smooth (κ : ℝ) (hκ : 0 < κ)
    (hvol : ∀ w, (smoothFibreMeasure X.C₀ X.smooth (N.P K X) (N.A K X) w).real Set.univ ≠ 0)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (x : ZhangSmoothBundle X) (hperp : FaltingsHodgePerp N X x.1)
    (hdeg : faltingsHodgeDeg X x.1 = 0) :
    (zhangSmoothPairing N X κ hvol).pair x x =
        -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X x.1) -
          κ * ∑ w, (w.mult : ℝ) * smoothFibreEnergy X.C₀ X.smooth (N.P K X) w (x.2 w) (x.2 w) ∧
      ((zhangSmoothPairing N X κ hvol).pair x x = 0 ↔
        IsOfFinAddOrder (faltingsHodgeCls N X x.1) ∧
          ∀ w, ∃ c : ℂ, x.2 w = complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth c) := by
  have hformula : (zhangSmoothPairing N X κ hvol).pair x x =
      -2 * (Module.finrank ℚ K : ℝ) * T.neronTate (faltingsHodgeCls N X x.1) -
        κ * ∑ w, (w.mult : ℝ) * smoothFibreEnergy X.C₀ X.smooth (N.P K X) w (x.2 w) (x.2 w) := by
    rw [(smooth_selfIntersection_le _ _ _ κ _ (fun _ => Nat.cast_nonneg _) hκ.le x hdeg).1,
      faltingsHodge_theorem4c N X T h05 h06 h07 x.1 hperp hdeg]
    rfl
  refine ⟨hformula, ?_⟩
  rw [faltings_smooth_hodge_index_eq_zero_iff N X κ hκ hvol T h05 h06 h07 x hdeg,
    faltingsHodge_perp_square_zero_iff N X T h05 h06 h07 x.1 hperp hdeg]

end Hodge

end ArithCoh.Zhang
