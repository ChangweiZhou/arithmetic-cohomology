import RequestProject.Parshin.PrymOneNodeBosonization.FaltingsShift
import RequestProject.Parshin.PrymOneNodeBosonization.NodeRR
import RequestProject.Parshin.PrymOneNodeBosonization.ZeroModeInsertion

/-! Calibration of the actual supplied K(q) determinant frame from
Wentworth's insertion formula, Addendum Proposition 3.1.
The inputs retain the positive spectral determinants, area, period
determinant and actual Gram determinant. The Quillen norm uses inverse
spectral torsion, and the Faltings K(q) frame uses sqrt(det Im Omega).
The analytic insertion theorem and geometric frame identifications are
not proved here. No calibration for every Prym root or target line is
asserted, and no identification with the old literal Jorgenson API is made.
-/

set_option autoImplicit false
noncomputable section
open NumberField Filter Topology

namespace ArithCoh.Parshin.PrymOneNodeBosonization
open MetrizedFractionalLine PrymAdelicPacket
open PrymArakelovSeparating

/-- Faltings minus Quillen ordinary log norm, in the K(q) insertion frame.
The positive constant is 2*pi in Wentworth's convention. -/
def insertionGamma (scalarT area twoPi : ℝ) : ℝ :=
  Real.log (scalarT/area)/2+Real.log twoPi/2

/-- Taking logarithms of the primitive positive insertion identity fixes
the Gram, area, period and spectral signs independently. -/
theorem insertion_log_identity (gram TKq periodDet scalarT area twoPi : ℝ)
    (hG : 0<gram) (hT : 0<TKq) (hY : 0<periodDet)
    (hS : 0<scalarT) (hA : 0<area) (hp : 0<twoPi)
    (hInsert : TKq/gram = twoPi*(scalarT/(area*periodDet))) :
    Real.log TKq-Real.log gram = Real.log twoPi+
      Real.log (scalarT/area)-Real.log periodDet := by
  have h := congrArg Real.log hInsert
  rw [Real.log_div hT.ne' hG.ne',
    Real.log_mul hp.ne' (div_pos hS (mul_pos hA hY)).ne',
    Real.log_div hS.ne' (mul_pos hA hY).ne',
    Real.log_mul hA.ne' hY.ne'] at h
  rw [Real.log_div hS.ne' hA.ne']
  linarith

/-- The ordinary inverse-torsion Quillen norm is sqrt(Gram/TKq).
The Faltings K(q) normalization is sqrt(periodDet), with both norms
positive. This theorem derives their ratio from the insertion identity. -/
theorem insertion_norm_calibration (gram TKq periodDet scalarT area twoPi : ℝ)
    (hG : 0<gram) (hT : 0<TKq) (hY : 0<periodDet)
    (hS : 0<scalarT) (hA : 0<area) (hp : 0<twoPi)
    (hInsert : TKq/gram = twoPi*(scalarT/(area*periodDet))) :
    Real.log (Real.sqrt periodDet)-Real.log (Real.sqrt (gram/TKq)) =
      insertionGamma scalarT area twoPi := by
  rw [Real.log_sqrt hY.le, Real.log_sqrt (div_pos hG hT).le,
    Real.log_div hG.ne' hT.ne']
  have h := insertion_log_identity gram TKq periodDet scalarT area twoPi
    hG hT hY hS hA hp hInsert
  unfold insertionGamma
  linarith

/-- In this calibrated inverse-torsion convention, Faltings minus Quillen
has NEGATIVE delta coefficient. The fixed genus constant is retained. -/
theorem insertionGamma_delta (scalarT area twoPi delta genusConstant : ℝ)
    (hDelta : delta = genusConstant-6*Real.log (scalarT/area)) :
    insertionGamma scalarT area twoPi =
      -delta/12+genusConstant/12+Real.log twoPi/2 := by
  unfold insertionGamma
  linarith

/-- The old literal squared-norm API and the calibrated K(q) equation
cannot describe the same pair of norms with the same varying delta.
Operator/genus constant changes alone do not remove this condition. -/
theorem literal_and_insertion_shifts_force_delta
    (f q delta genusConstant literalGenusConstant logTwoPi : ℝ)
    (hOld : f-q = (delta-literalGenusConstant)/12-logTwoPi/3)
    (hInsertion : f-q = -delta/12+genusConstant/12+logTwoPi/2) :
    delta = (genusConstant+literalGenusConstant)/2+5*logTwoPi := by
  linarith

variable {K : Type*} [Field K] [NumberField K]

/-- Supplied actual determinant lines with the primitive K(q) norm
identifications yield the calibrated comparison. Their lattices and
their geometric construction are not inferred from the analytic numbers. -/
theorem actual_kq_norm_calibration (F Q : MetrizedFractionalLine K)
    (w : InfinitePlace K) (gram TKq periodDet scalarT area twoPi : ℝ)
    (hG : 0<gram) (hT : 0<TKq) (hY : 0<periodDet)
    (hS : 0<scalarT) (hA : 0<area) (hp : 0<twoPi)
    (hInsert : TKq/gram = twoPi*(scalarT/(area*periodDet)))
    (hF : F.logMetric w = Real.log (Real.sqrt periodDet))
    (hQ : Q.logMetric w = Real.log (Real.sqrt (gram/TKq))) :
    F.logMetric w-Q.logMetric w = insertionGamma scalarT area twoPi := by
  rw [hF,hQ]
  exact insertion_norm_calibration gram TKq periodDet scalarT area twoPi
    hG hT hY hS hA hp hInsert

/-- Actual metric conversion from the supplied Faltings fractional line;
the integral lattice is retained and each place receives its own inputs. -/
def insertionQuillenLine (F : MetrizedFractionalLine K)
    (scalarT area twoPi : InfinitePlace K → ℝ) : MetrizedFractionalLine K :=
  quillenFromFaltings F (fun w => insertionGamma (scalarT w) (area w) (twoPi w))

theorem insertionQuillenLine_lattice (F : MetrizedFractionalLine K)
    (scalarT area twoPi : InfinitePlace K → ℝ) :
    (insertionQuillenLine F scalarT area twoPi).lattice = F.lattice := rfl

/-- The constructed line agrees at a place with an independently supplied
Quillen line satisfying the primitive Gram and spectral norm identities. -/
theorem insertionQuillenLine_matches (F Q : MetrizedFractionalLine K)
    (scalarT area twoPi : InfinitePlace K → ℝ) (w : InfinitePlace K)
    (gram TKq periodDet : ℝ)
    (hG : 0<gram) (hT : 0<TKq) (hY : 0<periodDet)
    (hS : 0<scalarT w) (hA : 0<area w) (hp : 0<twoPi w)
    (hInsert : TKq/gram = twoPi w*(scalarT w/(area w*periodDet)))
    (hF : F.logMetric w = Real.log (Real.sqrt periodDet))
    (hQ : Q.logMetric w = Real.log (Real.sqrt (gram/TKq))) :
    (insertionQuillenLine F scalarT area twoPi).logMetric w = Q.logMetric w := by
  rw [insertionQuillenLine,quillenFromFaltings_logMetric]
  have h := actual_kq_norm_calibration F Q w gram TKq periodDet
    (scalarT w) (area w) (twoPi w) hG hT hY hS hA hp hInsert hF hQ
  linarith

/-- All infinite-place multiplicities are kept in the arithmetic degree.
This formula does not replace any finite integral-index comparison. -/
theorem insertionQuillenLine_degree (F : MetrizedFractionalLine K)
    (scalarT area twoPi : InfinitePlace K → ℝ) :
    (insertionQuillenLine F scalarT area twoPi).degree = F.degree+
      integratedMetricChange (fun w => insertionGamma (scalarT w) (area w) (twoPi w)) := by
  exact quillenFromFaltings_degree F _

/-- The calibrated K(q) relation is compatible with the NodeRR sign.
This identifies the required fixed constant, rather than assuming a
variable delta/6 repair of the old literal comparison. -/
theorem actual_kq_node_equation (F Q : MetrizedFractionalLine K)
    (w : InfinitePlace K) (gram TKq periodDet scalarT area twoPi delta genusConstant : ℝ)
    (hG : 0<gram) (hT : 0<TKq) (hY : 0<periodDet)
    (hS : 0<scalarT) (hA : 0<area) (hp : 0<twoPi)
    (hInsert : TKq/gram = twoPi*(scalarT/(area*periodDet)))
    (hF : F.logMetric w = Real.log (Real.sqrt periodDet))
    (hQ : Q.logMetric w = Real.log (Real.sqrt (gram/TKq)))
    (hDelta : delta = genusConstant-6*Real.log (scalarT/area)) :
    12*Q.logMetric w = 12*F.logMetric w+delta-genusConstant-6*Real.log twoPi := by
  have h := actual_kq_norm_calibration F Q w gram TKq periodDet scalarT area twoPi
    hG hT hY hS hA hp hInsert hF hQ
  rw [insertionGamma_delta scalarT area twoPi delta genusConstant hDelta] at h
  linarith

/-- Complete primitive zero-mode-to-calibration pipeline. The insertion
ratio is PRODUCED from the simultaneous cubic errors and off-origin
insertion identity. Canonical/scalar spectral equality remains explicit,
as do the limiting normalized Gram and geometric norm identifications. -/
theorem actual_kq_node_from_zero_mode_errors {X : Type*} {l : Filter X} [NeBot l]
    (F Q : MetrizedFractionalLine K) (w : InfinitePlace K)
    (s evaluation twisted twistedInserted gram gramInserted : X → ℝ)
    (residue area canonicalDet scalarT insertedDet periodDet gramKq Ce Ct delta genusConstant : ℝ)
    (hs : Tendsto s l (𝓝 0)) (hsne : ∀ᶠ x in l, s x ≠ 0)
    (hResidue : residue ≠ 0) (hArea : 0<area) (hScalar : 0<scalarT)
    (hInserted : 0 < insertedDet) (hPeriod : 0 < periodDet) (hGramKq : 0 < gramKq)
    (hSpectral : canonicalDet = scalarT)
    (hEvaluationError : ∀ᶠ x in l,
      ‖evaluation x-residue^2*(s x)^2‖ ≤ Ce*‖s x‖^3)
    (hTwistedError : ∀ᶠ x in l,
      ‖twisted x-((4*Real.pi^2/area)*residue^2*canonicalDet)*(s x)^2‖ ≤ Ct*‖s x‖^3)
    (hInsertedLimit : Tendsto twistedInserted l (𝓝 insertedDet))
    (hGramLimit : Tendsto gram l (𝓝 periodDet))
    (hInsertedGramLimit : Tendsto gramInserted l (𝓝 gramKq))
    (hOffOrigin : ∀ᶠ x in l,
      2*Real.pi*evaluation x*(twistedInserted x/gramInserted x) = twisted x/gram x)
    (hF : F.logMetric w = Real.log (Real.sqrt periodDet))
    (hQ : Q.logMetric w = Real.log (Real.sqrt (gramKq/insertedDet)))
    (hDelta : delta = genusConstant-6*Real.log (scalarT/area)) :
    12*Q.logMetric w = 12*F.logMetric w+delta-genusConstant-6*Real.log (2*Real.pi) := by
  have hRatio := zero_mode_insertion_from_cubic_errors s evaluation twisted twistedInserted
    gram gramInserted residue area canonicalDet insertedDet periodDet gramKq Ce Ct
    hs hsne hResidue hPeriod.ne' hGramKq.ne' hEvaluationError hTwistedError
    hInsertedLimit hGramLimit hInsertedGramLimit hOffOrigin
  rw [hSpectral] at hRatio
  have hNormalized : insertedDet/gramKq =
      2*Real.pi*(scalarT/(area*periodDet)) := by
    rw [hRatio]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  exact actual_kq_node_equation F Q w gramKq insertedDet periodDet scalarT area
    (2*Real.pi) delta genusConstant hGramKq hInserted hPeriod hScalar hArea
    (mul_pos (by norm_num) Real.pi_pos) hNormalized hF hQ hDelta

/-- The actual K(q) Quillen profile is produced from the individual
insertion/norm identities, period profile and scalar delta profile.
It does not extend this calibration to all roots or the bicanonical line. -/
theorem actual_kq_quillen_profile {X : Type*} {l : Filter X} {L : X → ℝ}
    (F Q : X → MetrizedFractionalLine K) (w : InfinitePlace K)
    (gram TKq periodDet scalarT area delta : X → ℝ) (twoPi genusConstant : ℝ)
    (hPositive : ∀ᶠ x in l, 0<gram x ∧ 0<TKq x ∧ 0<periodDet x ∧
      0<scalarT x ∧ 0<area x) (hp : 0<twoPi)
    (hInsert : ∀ᶠ x in l, TKq x/gram x = twoPi*(scalarT x/(area x*periodDet x)))
    (hF : ∀ᶠ x in l, (F x).logMetric w = Real.log (Real.sqrt (periodDet x)))
    (hQ : ∀ᶠ x in l, (Q x).logMetric w = Real.log (Real.sqrt (gram x/TKq x)))
    (hDelta : ∀ᶠ x in l, delta x = genusConstant-6*Real.log (scalarT x/area x))
    (hPeriod : LogExpansion l L (fun x => Real.log (periodDet x)) 0 1)
    (hDeltaProfile : LogExpansion l L delta (11/9) (-6)) :
    LogExpansion l L (fun x => (Q x).logMetric w) (11/108) 0 := by
  have hMetric : LogExpansion l L (fun x => (F x).logMetric w) 0 (1/2) := by
    have hh := logExpansion_smul hPeriod (1/2)
    norm_num at hh
    apply PrymSeparatingRR.expansion_congr hh
    filter_upwards [hPositive,hF] with x hx hf
    rw [hf,Real.log_sqrt hx.2.2.1.le]
    ring
  apply one_node_base_quillen (-genusConstant-6*Real.log twoPi) hMetric hDeltaProfile
  filter_upwards [hPositive,hInsert,hF,hQ,hDelta] with x hpX hi hf hq hd
  have hn := actual_kq_node_equation (F x) (Q x) w (gram x) (TKq x) (periodDet x)
    (scalarT x) (area x) twoPi (delta x) genusConstant
    hpX.1 hpX.2.1 hpX.2.2.1 hpX.2.2.2.1 hpX.2.2.2.2 hp hi hf hq hd
  linarith

end ArithCoh.Parshin.PrymOneNodeBosonization
