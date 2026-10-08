import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine
import RequestProject.Parshin.PrymAdelicPacket.RRBridge

/-! Conditional algebra of a literal printed Faltings/Quillen comparison.
Jorgenson's H_F and H_Q denote squared norms. The printed Theorem 7.4
equation is transcribed as an explicit hypothesis, so ordinary norm logs
differ by gamma = -c_Delta/2 - log(2*pi) under that hypothesis. It is not
certified here as a geometric comparison theorem. No bound,
curve, analytic torsion operator, or determinant-cohomology isometry is
constructed here. Vertical, constant and RR-error lines are kept fixed.
The Jorgenson-normalized Faltings comparison is not identified with the
separate one-node Hodge/Quillen normalization by a constant: matching both
pointwise equations requires a variable delta/6 renormalization, as proved
below. No geometric identification of the two Faltings normalizations is
asserted. InsertionCalibration independently derives the opposite delta
coefficient from the addendum's K(q) insertion and inverse-torsion norm
inputs. The literal API here therefore remains a compatibility diagnostic;
it must not be identified with those calibrated norms. AddendumConstants
and AddendumScaling account for the fixed sign/operator constant changes.
The common metric shift below is a supplied-line tensor construction,
not a universal degree-independent geometric Faltings/Quillen isometry.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymOneNodeBosonization
open MetrizedFractionalLine PrymAdelicPacket PrymCorrelatedPacket
variable {K : Type*} [Field K] [NumberField K]

/-- Ordinary log norm of the Faltings frame minus that of the Quillen frame.
The scalar determinant uses Jorgenson's c_Delta convention. -/
def faltingsQuillenGamma (scalar logTwoPi : ℝ) : ℝ :=
  -scalar/2-logTwoPi

/-- The factor two comes from the squared-norm convention, not from an
arithmetic embedding multiplicity. -/
theorem ordinary_shift_from_squared_norms (f q scalar logTwoPi : ℝ)
    (h : 2*f = -scalar-2*logTwoPi+2*q) :
    f-q = faltingsQuillenGamma scalar logTwoPi := by
  unfold faltingsQuillenGamma
  linarith

/-- Jorgenson Theorem 7.3 is retained in its own scalar and genus-constant
normalization; no identification with Wentworth's constants is inserted. -/
theorem faltingsQuillenGamma_delta (scalar logTwoPi delta genusConstant : ℝ)
    (h : delta+8*logTwoPi = -6*scalar+genusConstant) :
    faltingsQuillenGamma scalar logTwoPi =
      (delta-genusConstant)/12-logTwoPi/3 := by
  unfold faltingsQuillenGamma
  linarith

/-- Exact normalization required to identify the separate supplied
Jorgenson and one-node Hodge/Quillen comparisons. This is a consequence
of the two pointwise equations, not a geometric comparison theorem. -/
theorem base_normalization_required
    (f q h delta nodeConstant genusConstant logTwoPi : ℝ)
    (hF : f-q = (delta-genusConstant)/12-logTwoPi/3)
    (hNode : 12*q = 12*h+delta+nodeConstant) :
    f-h = delta/6+(nodeConstant-genusConstant)/12-logTwoPi/3 := by
  linarith

/-- Identifying the two supplied base norms by a fixed additive constant
would force delta itself to be constant. Thus the missing normalization
cannot be suppressed in a nontrivial delta degeneration. -/
theorem fixed_base_difference_forces_delta
    (f q h delta nodeConstant genusConstant logTwoPi fixedDifference : ℝ)
    (hF : f-q = (delta-genusConstant)/12-logTwoPi/3)
    (hNode : 12*q = 12*h+delta+nodeConstant)
    (hFixed : f-h = fixedDifference) :
    delta = 6*fixedDifference-(nodeConstant-genusConstant)/2+2*logTwoPi := by
  have h := base_normalization_required f q h delta nodeConstant genusConstant logTwoPi hF hNode
  linarith

/-- Genuine change of metric, keeping the integral determinant lattice. -/
def quillenFromFaltings (F : MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) : MetrizedFractionalLine K :=
  metricShift F (fun w => -gamma w)

theorem quillenFromFaltings_lattice (F : MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) :
    (quillenFromFaltings F gamma).lattice = F.lattice := rfl

theorem quillenFromFaltings_logMetric (F : MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    (quillenFromFaltings F gamma).logMetric w = F.logMetric w-gamma w := rfl

/-- A supplied analytic squared-norm comparison identifies the constructed
metric with the independently supplied Quillen metric, place by place. -/
theorem quillenFromFaltings_matches_squared_relation
    (F Q : MetrizedFractionalLine K) (scalar : InfinitePlace K → ℝ)
    (logTwoPi : ℝ) (w : InfinitePlace K)
    (h : 2*F.logMetric w = -scalar w-2*logTwoPi+2*Q.logMetric w) :
    (quillenFromFaltings F (fun v => faltingsQuillenGamma (scalar v) logTwoPi)).logMetric w =
      Q.logMetric w := by
  rw [quillenFromFaltings_logMetric]
  have hs := ordinary_shift_from_squared_norms (F.logMetric w) (Q.logMetric w)
    (scalar w) logTwoPi h
  linarith

theorem quillenFromFaltings_degree (F : MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) :
    (quillenFromFaltings F gamma).degree = F.degree+integratedMetricChange gamma := by
  rw [quillenFromFaltings, metricShift_degree]
  simp only [integratedMetricChange, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The actual tensor construction of the corrected line after the common
Faltings-to-Quillen norm conversion for the target and all 63 roots. -/
def quillenCorrectedFromFaltings (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) : MetrizedFractionalLine K :=
  correctedLine (quillenFromFaltings target gamma)
    (fun i => quillenFromFaltings (roots i) gamma) vertical constant errorTarget errorRoots

theorem quillenCorrectedFromFaltings_lattice (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) :
    (quillenCorrectedFromFaltings target roots vertical constant errorTarget errorRoots gamma).lattice =
      (correctedLine target roots vertical constant errorTarget errorRoots).lattice := by
  simp only [quillenCorrectedFromFaltings, correctedLine_lattice,
    fractionalPacket, tensor, tensorPower_lattice, finiteTensor, dual,
    quillenFromFaltings_lattice]

/-- The normalized determinant weight is 1-6=-5. At the integral scale 756
the universal ordinary-norm shift survives with coefficient 3780. -/
theorem quillenCorrectedFromFaltings_logMetric (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    (quillenCorrectedFromFaltings target roots vertical constant errorTarget errorRoots gamma).logMetric w =
      (correctedLine target roots vertical constant errorTarget errorRoots).logMetric w+
        3780*gamma w := by
  simp only [quillenCorrectedFromFaltings, correctedLine_logMetric,
    fractionalPacket, tensor, PrymCorrelatedPacket.tensorPower_logMetric,
    finiteTensor, dual, quillenFromFaltings_logMetric, Fintype.card_fin, Nat.cast_ofNat]
  simp only [mul_sub, mul_neg, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem quillenCorrectedFromFaltings_degree (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) :
    (quillenCorrectedFromFaltings target roots vertical constant errorTarget errorRoots gamma).degree =
      (correctedLine target roots vertical constant errorTarget errorRoots).degree-
        3780*integratedMetricChange gamma := by
  rw [quillenCorrectedFromFaltings, correctedLine_degree, correctedLine_degree,
    fractionalPacket_degree_63, fractionalPacket_degree_63]
  simp_rw [quillenFromFaltings_degree]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Arithmetic degrees use minus the logarithm of the norm. The universal
shift therefore enters normalized degree with the negative coefficient 5. -/
theorem quillenCorrectedFromFaltings_normalized_degree (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) :
    (quillenCorrectedFromFaltings target roots vertical constant errorTarget errorRoots gamma).degree/756 =
      (correctedLine target roots vertical constant errorTarget errorRoots).degree/756-
        5*integratedMetricChange gamma := by
  rw [quillenCorrectedFromFaltings_degree]
  ring

theorem quillenCorrectedFromFaltings_local_cost (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (gamma : InfinitePlace K → ℝ) (w : InfinitePlace K) :
    -(quillenCorrectedFromFaltings target roots vertical constant errorTarget errorRoots gamma).logMetric w/756 =
      -(correctedLine target roots vertical constant errorTarget errorRoots).logMetric w/756-
        5*gamma w := by
  rw [quillenCorrectedFromFaltings_logMetric]
  ring

end ArithCoh.Parshin.PrymOneNodeBosonization
