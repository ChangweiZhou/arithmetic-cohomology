import RequestProject.Parshin.PrymSeparatingRR.Expansion
import RequestProject.Parshin.PrymArakelovSeparating.SourceExpansion
import RequestProject.Parshin.PrymOneNodeMetric.TensorMetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
Analytic consumer for `prym_cover_reduction.tex`, §§3, 6–7.

The spectral statements concern the pulled-back base metric and unitary
coefficient metrics. The intrinsic Arakelov degeneration statements below
have a separate interface. No equality of these two metrics is asserted.

The geometric inputs are actual period Gram matrices, a positive normalized
matrix limit, the continuous extensions in de Jong's Theorem 1.1 and formulas
(1.5)–(1.7), and regular-frame comparison maps. Final linear/logarithmic
profiles, bounded errors, and their signs are conclusions. This file does
not construct semistable families, period maps, sector Laplacians, meromorphic
continuations, integral character lattices, or a global kernel-degree bound.

-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators ComplexOrder

namespace ArithCoh.Parshin.PrymCommonCover

open PrymArakelovSeparating PrymSeparatingRR

section SpectralContinuation

variable {I : Type*} [Fintype I]

/-- The actual continued scalar zeta functions in a pulled-back-metric sector
realization. Local additivity is the continuation of the spectral direct sum,
not an assertion about the cover's intrinsic Arakelov Laplacian. The actual
Laplacians and their spectral identification remain geometric foundations. -/
structure PulledBackSpectralContinuation (I : Type*) [Fintype I] where
  coverZeta : ℂ → ℂ
  sectorZeta : I → ℂ → ℂ
  sectorDerivative : I → ℂ
  sector_hasDerivAt : ∀ i, HasDerivAt (sectorZeta i) (sectorDerivative i) 0
  continuation_identity : coverZeta =ᶠ[𝓝 (0 : ℂ)] fun z => ∑ i, sectorZeta i z

namespace PulledBackSpectralContinuation

variable (S : PulledBackSpectralContinuation I)

/-- Differentiation of the actual finite sum followed by local congruence. -/
theorem cover_hasDerivAt :
    HasDerivAt S.coverZeta (∑ i, S.sectorDerivative i) 0 := by
  have h : HasDerivAt (fun z => ∑ i, S.sectorZeta i z)
      (∑ i, S.sectorDerivative i) 0 := by
    simpa using (HasDerivAt.fun_sum
      (u := Finset.univ) (fun i _ => S.sector_hasDerivAt i))
  exact h.congr_of_eventuallyEq S.continuation_identity

theorem cover_derivative_sum :
    deriv S.coverZeta 0 = ∑ i, deriv (S.sectorZeta i) 0 := by
  rw [S.cover_hasDerivAt.deriv]
  apply Finset.sum_congr rfl
  intro i _
  exact (S.sector_hasDerivAt i).deriv.symm

end PulledBackSpectralContinuation

/-- The real logarithm of a zeta-regularized determinant, with zero eigenvalues
already omitted in the realized zeta function. No logarithm branch is chosen. -/
def zetaLogDeterminant (ζ : ℂ → ℂ) : ℝ := -(deriv ζ 0).re

theorem pulledBack_zeta_logDeterminant_sum
    (S : PulledBackSpectralContinuation I) :
    zetaLogDeterminant S.coverZeta =
      ∑ i, zetaLogDeterminant (S.sectorZeta i) := by
  unfold zetaLogDeterminant
  rw [S.cover_derivative_sum]
  simp

end SpectralContinuation

section ContinuousExtensions

/-- A published continuous-extension statement gives an actual finite limit
of the raw remainder. In particular it supplies no precomputed O(1) bound. -/
theorem remainder_limit_of_continuous_extension
    {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    (z : X → Y) (y₀ : Y) (e : Y → ℝ) (r : X → ℝ)
    (hz : Tendsto z l (𝓝 y₀)) (he : ContinuousAt e y₀)
    (hr : r =ᶠ[l] fun x => e (z x)) :
    Tendsto r l (𝓝 (e y₀)) := by
  exact (he.tendsto.comp hz).congr' hr.symm

theorem expansion_of_continuous_extension
    {X Y : Type*} [TopologicalSpace Y] {l : Filter X}
    (L f : X → ℝ) (a b : ℝ) (z : X → Y) (y₀ : Y) (e : Y → ℝ)
    (hz : Tendsto z l (𝓝 y₀)) (he : ContinuousAt e y₀)
    (hr : (fun x => f x - a * L x - b * Real.log (L x)) =ᶠ[l]
      fun x => e (z x)) :
    LogExpansion l L f a b :=
  logExpansion_of_remainder_limit
    (remainder_limit_of_continuous_extension z y₀ e _ hz he hr)

/-- A genuine regular change-of-frame matrix has a convergent logarithmic
determinant norm. This supplies the unit correction in the character/source
comparisons; it is stronger than assuming a bounded frame error. -/
theorem regular_matrix_frame_error_limit
    {X I : Type*} [Fintype I] [DecidableEq I] {l : Filter X}
    (M : X → Matrix I I ℂ) (M₀ : Matrix I I ℂ)
    (hM : Tendsto M l (𝓝 M₀)) (hunit : IsUnit M₀) :
    Tendsto (fun x => Real.log ‖(M x).det‖) l (𝓝 (Real.log ‖M₀.det‖)) := by
  have hd : M₀.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hdet : Tendsto (fun x => (M x).det) l (𝓝 M₀.det) :=
    (continuous_id.matrix_det.tendsto M₀).comp hM
  exact (Real.continuousAt_log (ne_of_gt (norm_pos_iff.mpr hd))).tendsto.comp hdet.norm

end ContinuousExtensions

section PeriodGrams

/-- Positivity of a Hermitian Gram form implies positivity of the real
determinant in arbitrary finite coordinates. -/
theorem positive_gram_determinant_re
    {I : Type*} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℂ) (hG : G.PosDef) : 0 < G.det.re :=
  (RCLike.pos_iff.mp hG.det_pos).1

/-- An adapted period basis, with component and graph directions separate.
The final empty summand permits reuse of the already checked Gram congruence. -/
abbrev PeriodCoordinates (componentRank graphRank : ℕ) :=
  Fin componentRank ⊕ (Fin graphRank ⊕ Fin 0)

abbrev PeriodMatrix (componentRank graphRank : ℕ) :=
  Matrix (PeriodCoordinates componentRank graphRank)
    (PeriodCoordinates componentRank graphRank) ℂ

/-- Actual normalization of a period Gram matrix, rather than a supplied
determinant profile. The singular block is scaled by L^(-1/2) on both sides. -/
def normalizedPeriodGram (componentRank graphRank : ℕ) (L : ℝ)
    (P : PeriodMatrix componentRank graphRank) :
    PeriodMatrix componentRank graphRank :=
  PrymSeparating.gradedGram componentRank graphRank 0
    ((Real.sqrt L)⁻¹ : ℂ) P

/-- Entrywise normalized plumbing limits assemble into the matrix limit.
They can be obtained from de Jong's actual monodromy/holomorphic period
expansion (Proposition 11.2), before any determinant is taken. -/
theorem normalized_period_limit_of_entries
    {X : Type*} {l : Filter X} (c b : ℕ) (L : X → ℝ)
    (P : X → PeriodMatrix c b) (P₀ : PeriodMatrix c b)
    (h : ∀ i j, Tendsto (fun x => normalizedPeriodGram c b (L x) (P x) i j)
      l (𝓝 (P₀ i j))) :
    Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀) := by
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => h i j))

theorem normalized_period_determinant (c b : ℕ) (L : ℝ)
    (P : PeriodMatrix c b) :
    (normalizedPeriodGram c b L P).det.re =
      (Real.sqrt L)⁻¹ ^ (2 * b) * P.det.re := by
  simpa [normalizedPeriodGram] using
    PrymSeparating.graded_real_gram_determinant c b 0 (Real.sqrt L)⁻¹ P

/-- The b1 coefficient follows from positivity and the actual normalized
matrix limit. Neither a log-determinant expansion nor a coefficient is an
input. Positivity of the raw period determinant is also derived. -/
theorem period_logdet_remainder_limit
    {X : Type*} {l : Filter X} (c b : ℕ) (L : X → ℝ)
    (hL : Tendsto L l atTop) (P : X → PeriodMatrix c b)
    (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    Tendsto (fun x => Real.log (P x).det.re - (b : ℝ) * Real.log (L x))
      l (𝓝 (Real.log P₀.det.re)) := by
  have hd₀ : 0 < P₀.det.re := (RCLike.pos_iff.mp hpositive.det_pos).1
  have hdet : Tendsto (fun x =>
      (normalizedPeriodGram c b (L x) (P x)).det.re) l (𝓝 P₀.det.re) :=
    (Complex.continuous_re.tendsto _).comp
      ((continuous_id.matrix_det.tendsto P₀).comp hP)
  have hlog := (Real.continuousAt_log (ne_of_gt hd₀)).tendsto.comp hdet
  apply hlog.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hdet.eventually (eventually_gt_nhds hd₀)] with x hx hdx
  have hs : 0 < Real.sqrt (L x) := Real.sqrt_pos.mpr hx
  have hscale : 0 < (Real.sqrt (L x))⁻¹ ^ (2 * b) :=
    pow_pos (inv_pos.mpr hs) _
  have hd : 0 < (P x).det.re := by
    rw [normalized_period_determinant] at hdx
    nlinarith
  dsimp only [Function.comp_apply]
  rw [normalized_period_determinant,
    Real.log_mul (ne_of_gt hscale) (ne_of_gt hd),
    Real.log_pow, Real.log_inv, Real.log_sqrt (le_of_lt hx)]
  push_cast
  ring

theorem period_determinant_eventually_positive
    {X : Type*} {l : Filter X} (c b : ℕ) (L : X → ℝ)
    (hL : Tendsto L l atTop) (P : X → PeriodMatrix c b)
    (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) : ∀ᶠ x in l, 0 < (P x).det.re := by
  have hd₀ : 0 < P₀.det.re := (RCLike.pos_iff.mp hpositive.det_pos).1
  have hdet : Tendsto (fun x =>
      (normalizedPeriodGram c b (L x) (P x)).det.re) l (𝓝 P₀.det.re) :=
    (Complex.continuous_re.tendsto _).comp
      ((continuous_id.matrix_det.tendsto P₀).comp hP)
  filter_upwards [hL.eventually (eventually_gt_atTop (0 : ℝ)),
    hdet.eventually (eventually_gt_nhds hd₀)] with x hx hdx
  have hs : 0 < (Real.sqrt (L x))⁻¹ ^ (2 * b) :=
    pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr hx)) _
  rw [normalized_period_determinant] at hdx
  nlinarith

theorem period_logdet_expansion
    {X : Type*} {l : Filter X} (c b : ℕ) (L : X → ℝ)
    (hL : Tendsto L l atTop) (P : X → PeriodMatrix c b)
    (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    LogExpansion l L (fun x => Real.log (P x).det.re) 0 b := by
  apply logExpansion_of_remainder_limit
  simpa using period_logdet_remainder_limit c b L hL P P₀ hP hpositive

theorem period_hodgeGram_expansion
    {X : Type*} {l : Filter X} (c b : ℕ) (L : X → ℝ)
    (hL : Tendsto L l atTop) (P : X → PeriodMatrix c b)
    (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    LogExpansion l L (fun x => Real.log (PrymSeparating.gramDeterminantNorm (P x)))
      0 ((b : ℝ) / 2) := by
  have h := logExpansion_smul (period_logdet_expansion c b L hL P P₀ hP hpositive) (1/2)
  have h' : LogExpansion l L (fun x => (1/2) * Real.log (P x).det.re)
      0 ((b : ℝ) / 2) := by
    convert h using 1 <;> ring
  apply expansion_congr h'
  filter_upwards [period_determinant_eventually_positive c b L hL P P₀ hP hpositive]
    with x hx
  unfold PrymSeparating.gramDeterminantNorm
  rw [Real.log_sqrt (le_of_lt hx)]
  ring

end PeriodGrams

section IntrinsicArakelovDegeneration

variable {X : Type*} {l : Filter X}

/-- Original smoothing length; degeneration statements are used on a
punctured trait where this tends to positive infinity. -/
def smoothingLogLength (z : ℂ) : ℝ := -Real.log ‖z‖

theorem smoothingLogLength_pow (z : ℂ) (m : ℕ) :
    smoothingLogLength (z ^ m) = (m : ℝ) * smoothingLogLength z := by
  rw [smoothingLogLength, norm_pow, Real.log_pow]
  unfold smoothingLogLength
  ring

/-- Standard intrinsic-Arakelov analytic foundations expressed in raw
remainder form. de Jong's continuous extensions imply these finite limits
by `remainder_limit_of_continuous_extension`. The graph volume and epsilon
are inputs from an actual semistable model, not final analytic slopes.

The hodge/Quillen functions are logarithms of norms of regular determinant
frames. The exact comparison includes the genus normalization constant.
The raw period Gram is supplied by the actual geometric period realization. -/
structure IntrinsicArakelovInputs (L : X → ℝ) (c b : ℕ)
    (P : X → PeriodMatrix c b) (volume epsilon : ℝ) where
  delta : X → ℝ
  hodge : X → ℝ
  quillen : X → ℝ
  deltaRemainder : ℝ
  hodgeRemainder : ℝ
  delta_extension : Tendsto
    (fun x => delta x - (volume + epsilon) * L x + 6 * Real.log (P x).det.re)
    l (𝓝 deltaRemainder)
  hodge_extension : Tendsto
    (fun x => hodge x - (1/2) * Real.log (P x).det.re)
    l (𝓝 hodgeRemainder)
  genusConstant : ℝ
  quillen_comparison : ∀ᶠ x in l,
    12 * quillen x = 12 * hodge x + delta x + genusConstant

namespace IntrinsicArakelovInputs

variable {L : X → ℝ} {c b : ℕ} {P : X → PeriodMatrix c b}
  {volume epsilon : ℝ}
  (A : IntrinsicArakelovInputs (l := l) L c b P volume epsilon)

/-- Rescale the actual plumbing length before applying the intrinsic
degeneration consumer. For t=u² this changes cover node-volume 32 over the
u-disc into volume 16 relative to log|t|^-1. The conversion is exact and
does not supply a final delta or Quillen coefficient. -/
def of_length_rescaling (L' : X → ℝ) (m : ℝ) (hm : m ≠ 0)
    (hLength : ∀ᶠ x in l, L' x = m * L x) :
    IntrinsicArakelovInputs (l := l) L' c b P (volume/m) (epsilon/m) where
  delta := A.delta
  hodge := A.hodge
  quillen := A.quillen
  deltaRemainder := A.deltaRemainder
  hodgeRemainder := A.hodgeRemainder
  delta_extension := by
    apply A.delta_extension.congr'
    filter_upwards [hLength] with x hx
    rw [hx]
    field_simp [hm]
  hodge_extension := A.hodge_extension
  genusConstant := A.genusConstant
  quillen_comparison := A.quillen_comparison

theorem delta_profile (hL : Tendsto L l atTop) (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    LogExpansion l L A.delta (volume + epsilon) (-6 * (b : ℝ)) := by
  have hp := period_logdet_remainder_limit c b L hL P P₀ hP hpositive
  apply logExpansion_of_remainder_limit
    (r := A.deltaRemainder - 6 * Real.log P₀.det.re)
  apply (A.delta_extension.sub ((tendsto_const_nhds (x := (6 : ℝ))).mul hp)).congr'
  exact Eventually.of_forall (fun _ => by dsimp; ring)

theorem hodge_profile (hL : Tendsto L l atTop) (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    LogExpansion l L A.hodge 0 ((b : ℝ) / 2) := by
  have hp := period_logdet_remainder_limit c b L hL P P₀ hP hpositive
  apply logExpansion_of_remainder_limit
    (r := A.hodgeRemainder + (1/2) * Real.log P₀.det.re)
  apply (A.hodge_extension.add
    ((tendsto_const_nhds (x := (1/2 : ℝ))).mul hp)).congr'
  exact Eventually.of_forall (fun _ => by dsimp; ring)

/-- The b1 log L terms cancel as a proved consequence of the Hodge and delta
identities. No Quillen profile is assumed. -/
theorem quillen_profile (hL : Tendsto L l atTop) (P₀ : PeriodMatrix c b)
    (hP : Tendsto (fun x => normalizedPeriodGram c b (L x) (P x)) l (𝓝 P₀))
    (hpositive : P₀.PosDef) :
    LogExpansion l L A.quillen ((volume + epsilon) / 12) 0 := by
  have hs := logExpansion_add
    (logExpansion_smul (A.hodge_profile hL P₀ hP hpositive) 12)
    (A.delta_profile hL P₀ hP hpositive)
  have hs' : LogExpansion l L (fun x => 12 * A.hodge x + A.delta x)
      (volume + epsilon) 0 := by
    convert hs using 1 <;> ring
  have hq := expansion_from_twelfth hs'
    (expansion_const l L A.genusConstant) A.quillen_comparison
  simpa using hq

end IntrinsicArakelovInputs

/-- Generic cover defect. The degree and the two geometric graph coefficients
are retained explicitly, so this deduction is not confined to genus three. -/
theorem delta_cover_defect_profile
    {L base cover : X → ℝ} {ab ac : ℝ} {bb bc : ℕ} (d : ℝ)
    (hb : LogExpansion l L base ab (-6 * (bb : ℝ)))
    (hc : LogExpansion l L cover ac (-6 * (bc : ℝ))) :
    LogExpansion l L (fun x => cover x - d * base x)
      (ac - d * ab) (-6 * ((bc : ℝ) - d * bb)) := by
  have h := logExpansion_sub hc (logExpansion_smul hb d)
  convert h using 1
  ring

theorem quillen_cover_defect_profile
    {L base cover : X → ℝ} {ab ac : ℝ} (d : ℝ)
    (hb : LogExpansion l L base (ab/12) 0)
    (hc : LogExpansion l L cover (ac/12) 0) :
    LogExpansion l L (fun x => cover x - d * base x) ((ac-d*ab)/12) 0 := by
  have h := logExpansion_sub hc (logExpansion_smul hb d)
  convert h using 1 <;> ring

/-- Tensor powers multiply logarithms of norms; an arithmetic degree uses
the negative logarithm of the norm. The two signs are recorded separately. -/
theorem norm_power_and_archimedean_degree_profile
    {L logNorm : X → ℝ} {a b : ℝ} (n : ℝ)
    (h : LogExpansion l L logNorm a b) :
    LogExpansion l L (fun x => n * logNorm x) (n*a) (n*b) ∧
    LogExpansion l L (fun x => -(n * logNorm x)) (-(n*a)) (-(n*b)) := by
  constructor
  · exact logExpansion_smul h n
  · simpa using logExpansion_smul (logExpansion_smul h n) (-1)

end IntrinsicArakelovDegeneration

section GenusThreeProfiles

variable {X : Type*} {l : Filter X} {L : X → ℝ}

/-- Separating base graph data: volume 1, epsilon 5/3, b1=0. The cover
K(16,4) graph data: volume 64, epsilon 8048/129, b1=45. Identification of
these data with an actual family is a geometric graph-model foundation. -/
theorem separating_delta_defect
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 3 0) (PC : X → PeriodMatrix 84 45)
    (PB₀ : PeriodMatrix 3 0) (PC₀ : PeriodMatrix 84 45)
    (hPB : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 84 45 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) L 3 0 PB 1 (5/3))
    (C : IntrinsicArakelovInputs (l := l) L 84 45 PC 64 (8048/129)) :
    LogExpansion l L (fun x => C.delta x - 64 * B.delta x)
      (-(1904/43)) (-270) := by
  have h := delta_cover_defect_profile 64
    (B.delta_profile hL PB₀ hPB hB) (C.delta_profile hL PC₀ hPC hC)
  norm_num at h
  exact h

theorem separating_quillen_defect
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 3 0) (PC : X → PeriodMatrix 84 45)
    (PB₀ : PeriodMatrix 3 0) (PC₀ : PeriodMatrix 84 45)
    (hPB : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 84 45 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) L 3 0 PB 1 (5/3))
    (C : IntrinsicArakelovInputs (l := l) L 84 45 PC 64 (8048/129)) :
    LogExpansion l L (fun x => C.quillen x - 64 * B.quillen x)
      (-(476/129)) 0 := by
  have h := quillen_cover_defect_profile 64
    (B.quillen_profile hL PB₀ hPB hB) (C.quillen_profile hL PC₀ hPC hC)
  norm_num at h
  exact h

/-- Original-base length convention after t=u²: base volume 1, epsilon 2/9,
period rank 1; cover volume 16, epsilon 2696/387, period rank 31. In particular
this interface does not assign volume 64 to the admissible cover graph. -/
theorem nonseparating_delta_defect
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 2 1) (PC : X → PeriodMatrix 98 31)
    (PB₀ : PeriodMatrix 2 1) (PC₀ : PeriodMatrix 98 31)
    (hPB : Tendsto (fun x => normalizedPeriodGram 2 1 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 98 31 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) L 2 1 PB 1 (2/9))
    (C : IntrinsicArakelovInputs (l := l) L 98 31 PC 16 (2696/387)) :
    LogExpansion l L (fun x => C.delta x - 64 * B.delta x)
      (-(2376/43)) 198 := by
  have h := delta_cover_defect_profile 64
    (B.delta_profile hL PB₀ hPB hB) (C.delta_profile hL PC₀ hPC hC)
  norm_num at h
  exact h

theorem nonseparating_quillen_defect
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 2 1) (PC : X → PeriodMatrix 98 31)
    (PB₀ : PeriodMatrix 2 1) (PC₀ : PeriodMatrix 98 31)
    (hPB : Tendsto (fun x => normalizedPeriodGram 2 1 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 98 31 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) L 2 1 PB 1 (2/9))
    (C : IntrinsicArakelovInputs (l := l) L 98 31 PC 16 (2696/387)) :
    LogExpansion l L (fun x => C.quillen x - 64 * B.quillen x)
      (-(198/43)) 0 := by
  have h := quillen_cover_defect_profile 64
    (B.quillen_profile hL PB₀ hPB hB) (C.quillen_profile hL PC₀ hPC hC)
  norm_num at h
  exact h

/-- Apply the published semistable u-disc theorem, then derive the original
t-length convention by the exact t=u² relation. Node volumes 2 and 32,
and epsilon values 4/9 and 5392/387, are doubled u-disc graph data. The
resulting original-length cover volume is 16. No regular Prym source-frame
identification over the ramified boundary is included. -/
theorem nonseparating_defects_after_double_base_change
    (Lu : X → ℝ) (hLength : ∀ᶠ x in l, L x = 2 * Lu x)
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 2 1) (PC : X → PeriodMatrix 98 31)
    (PB₀ : PeriodMatrix 2 1) (PC₀ : PeriodMatrix 98 31)
    (hPB : Tendsto (fun x => normalizedPeriodGram 2 1 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 98 31 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) Lu 2 1 PB 2 (4/9))
    (C : IntrinsicArakelovInputs (l := l) Lu 98 31 PC 32 (5392/387)) :
    LogExpansion l L (fun x => C.delta x - 64 * B.delta x) (-(2376/43)) 198 ∧
    LogExpansion l L (fun x => C.quillen x - 64 * B.quillen x) (-(198/43)) 0 := by
  let B' := B.of_length_rescaling L 2 (by norm_num) hLength
  let C' := C.of_length_rescaling L 2 (by norm_num) hLength
  constructor
  · have h := delta_cover_defect_profile 64
      (B'.delta_profile hL PB₀ hPB hB) (C'.delta_profile hL PC₀ hPC hC)
    norm_num at h
    exact h
  · have h := quillen_cover_defect_profile 64
      (B'.quillen_profile hL PB₀ hPB hB) (C'.quillen_profile hL PC₀ hPC hC)
    norm_num at h
    exact h

theorem separating_inverse_sixth_and_archimedean_sign
    {a : X → ℝ} (h : LogExpansion l L a (-(476/129)) 0) :
    LogExpansion l L (fun x => -6 * a x) (952/43) 0 ∧
    LogExpansion l L (fun x => -(-6 * a x)) (-(952/43)) 0 := by
  have hs := norm_power_and_archimedean_degree_profile (-6) h
  norm_num at hs
  simpa only [neg_mul, neg_neg] using hs

theorem nonseparating_inverse_sixth_and_archimedean_sign
    {a : X → ℝ} (h : LogExpansion l L a (-(198/43)) 0) :
    LogExpansion l L (fun x => -6 * a x) (1188/43) 0 ∧
    LogExpansion l L (fun x => -(-6 * a x)) (-(1188/43)) 0 := by
  have hs := norm_power_and_archimedean_degree_profile (-6) h
  norm_num at hs
  simpa only [neg_mul, neg_neg] using hs

end GenusThreeProfiles

section SeparatingSource

variable {X : Type*} {l : Filter X} {L : X → ℝ}

/-- The rank-two source exponent and its metric constant are obtained from
the actual restricted tensor Gram matrix, not supplied as a norm identity.
The mixed tensor is `(u ⊗ v + v ⊗ u)/2`, so the constant is `-log(2)/2`. -/
theorem symmetricSquare_log_gram_norm
    (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.PosDef) :
    Real.log (PrymSeparating.gramDeterminantNorm
      (PrymOneNodeMetric.symmetricSquareGram H)) =
      3 * Real.log (PrymSeparating.gramDeterminantNorm H) - (1/2) * Real.log 2 := by
  have hd : 0 < H.det.re := (RCLike.pos_iff.mp hH.det_pos).1
  have hreal : H.det = (H.det.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using (RCLike.pos_iff.mp hH.det_pos).2
  have hs : (PrymOneNodeMetric.symmetricSquareGram H).det.re = H.det.re ^ 3 / 2 := by
    rw [PrymOneNodeMetric.symmetricSquareGram_det, hreal]
    simp [← Complex.ofReal_pow]
  unfold PrymSeparating.gramDeterminantNorm
  rw [hs, Real.log_sqrt (by positivity), Real.log_sqrt (le_of_lt hd),
    Real.log_div (pow_ne_zero _ (ne_of_gt hd)) (by norm_num), Real.log_pow]
  ring

theorem symmetricSquare_packet_log_gram_norm
    {I : Type*} [Fintype I]
    (H : I → Matrix (Fin 2) (Fin 2) ℂ) (hH : ∀ i, (H i).PosDef) :
    (∑ i, Real.log (PrymSeparating.gramDeterminantNorm
      (PrymOneNodeMetric.symmetricSquareGram (H i)))) =
      3 * (∑ i, Real.log (PrymSeparating.gramDeterminantNorm (H i))) -
        (Fintype.card I : ℝ) * ((1/2) * Real.log 2) := by
  simp_rw [symmetricSquare_log_gram_norm _ (hH _)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

set_option maxRecDepth 4096 in
/-- Actual source congruence with an invertible regular-frame correction.
The checked source Gram theorem derives 135/2; only the normalized Gram
matrix and the logarithm of the regular change-of-frame unit have limits. -/
theorem separating_source_profile_of_gradedGram
    (hL : Tendsto L l atTop)
    (G : X → Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (G₀ : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (hG : Tendsto G l (𝓝 G₀)) (hpositive : G₀.PosDef)
    (source frameError : X → ℝ) (e₀ : ℝ)
    (he : Tendsto frameError l (𝓝 e₀))
    (hframe : ∀ᶠ x in l, source x =
      Real.log (PrymSeparating.gramDeterminantNorm
        (PrymSeparating.gradedGram 99 45 45 (Real.sqrt (L x) : ℂ) (G x))) +
          frameError x) :
    LogExpansion l L source 0 (135/2) := by
  have hd : 0 < G₀.det.re := positive_gram_determinant_re G₀ hpositive
  have hsource := PrymArakelovSeparating.separating_source_log_expansion
    L hL G G₀ hG hd
  have herror : LogExpansion l L frameError 0 0 := by
    apply logExpansion_of_remainder_limit
    simpa using he
  simpa using expansion_congr (logExpansion_add hsource herror)
    (hframe.mono (fun _ hx => hx.symm))

/-- The regular separating character decomposition compares the actual cover
Hodge determinant with the base and nontrivial sectors, up to a unit. This
identity is the geometric frame realization; it is not a root slope input. -/
theorem separating_root_hodge_sum_from_cover
    {I : Type*} [Fintype I]
    (hL : Tendsto L l atTop)
    (PB : X → PeriodMatrix 3 0) (PC : X → PeriodMatrix 84 45)
    (PB₀ : PeriodMatrix 3 0) (PC₀ : PeriodMatrix 84 45)
    (hPB : Tendsto (fun x => normalizedPeriodGram 3 0 (L x) (PB x)) l (𝓝 PB₀))
    (hPC : Tendsto (fun x => normalizedPeriodGram 84 45 (L x) (PC x)) l (𝓝 PC₀))
    (hB : PB₀.PosDef) (hC : PC₀.PosDef)
    (B : IntrinsicArakelovInputs (l := l) L 3 0 PB 1 (5/3))
    (C : IntrinsicArakelovInputs (l := l) L 84 45 PC 64 (8048/129))
    (rootHodge : I → X → ℝ) (frameError : X → ℝ) (e₀ : ℝ)
    (he : Tendsto frameError l (𝓝 e₀))
    (hframe : ∀ᶠ x in l, (∑ i, rootHodge i x) =
      C.hodge x - B.hodge x + frameError x) :
    LogExpansion l L (fun x => ∑ i, rootHodge i x) 0 (45/2) := by
  have herror : LogExpansion l L frameError 0 0 := by
    apply logExpansion_of_remainder_limit
    simpa using he
  have h := logExpansion_add
    (logExpansion_sub (C.hodge_profile hL PC₀ hPC hC)
      (B.hodge_profile hL PB₀ hPB hB)) herror
  norm_num at h
  exact expansion_congr h (hframe.mono (fun _ hx => hx.symm))

/-- det Sym² multiplies each rank-two determinant exponent by three. The
regular source-frame identity includes its fixed tensor-quotient metric
normalization and any regular unit. No target or kernel norm is involved. -/
theorem separating_source_from_root_determinants
    {I : Type*} [Fintype I] (rootHodge : I → X → ℝ)
    (hroots : LogExpansion l L (fun x => ∑ i, rootHodge i x) 0 (45/2))
    (source frameError : X → ℝ) (e₀ : ℝ)
    (he : Tendsto frameError l (𝓝 e₀))
    (hframe : ∀ᶠ x in l, source x = 3 * (∑ i, rootHodge i x) + frameError x) :
    LogExpansion l L source 0 (135/2) := by
  have herror : LogExpansion l L frameError 0 0 := by
    apply logExpansion_of_remainder_limit
    simpa using he
  have h := logExpansion_add (logExpansion_smul hroots 3) herror
  norm_num at h
  exact expansion_congr h (hframe.mono (fun _ hx => hx.symm))

/-- A regular full-source frame is compared to the direct sum of actual
rank-two symmetric tensor metrics. Positivity, the exact Gram determinant
calculation, and a regular unit derive the source profile. The caller never
supplies a factor-three metric identity or a final source slope. -/
theorem separating_source_from_actual_root_grams
    {I : Type*} [Fintype I]
    (H : I → X → Matrix (Fin 2) (Fin 2) ℂ)
    (hH : ∀ᶠ x in l, ∀ i, (H i x).PosDef)
    (hroots : LogExpansion l L
      (fun x => ∑ i, Real.log (PrymSeparating.gramDeterminantNorm (H i x))) 0 (45/2))
    (source frameError : X → ℝ) (e₀ : ℝ)
    (he : Tendsto frameError l (𝓝 e₀))
    (hframe : ∀ᶠ x in l, source x =
      (∑ i, Real.log (PrymSeparating.gramDeterminantNorm
        (PrymOneNodeMetric.symmetricSquareGram (H i x)))) + frameError x) :
    LogExpansion l L source 0 (135/2) := by
  let k : ℝ := (Fintype.card I : ℝ) * ((1/2) * Real.log 2)
  apply separating_source_from_root_determinants
    (fun i x => Real.log (PrymSeparating.gramDeterminantNorm (H i x))) hroots
    source (fun x => frameError x - k) (e₀ - k)
    (he.sub_const k)
  filter_upwards [hH, hframe] with x hx hfx
  rw [hfx, symmetricSquare_packet_log_gram_norm (fun i => H i x) hx]
  dsimp [k]
  ring

/- No analogue identifying all 63 nonseparating regular Prym frames is
claimed here: the ramified root-lattice comparison over the u-disc remains
necessary. Neither source construction controls a target quotient metric,
an integral determinant index, or the global multiplication-kernel degree. -/

end SeparatingSource

end ArithCoh.Parshin.PrymCommonCover
