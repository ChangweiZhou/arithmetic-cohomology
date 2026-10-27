module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelGauge
public import RequestProject.Jorgenson.ForwardSpinAssociatedSectionL2Norm
public import RequestProject.Jorgenson.ForwardSpinAssociatedTopologicalLine
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Tactic.Ring

/-!
# J09d3b3a: ACTUAL measurable original associated-spin sections in a Borel gauge

The previous new producer constructs a genuinely BOREL global lift
sigma_c : B -> X_c of the independently original physical complex
cover pi_c : X_c -> B, and its measurable deck sign chi_c(x)=±1.
Unlike the earlier arbitrary choice of physical lift, sigma_c is
proved measurable using Mathlib's AddCircle Ico Borel section and
the actual x/y/diagonal covering integer period matrices.

For any measurable complex coefficient g : B -> C we now build an
ACTUAL measurable section of the original physical associated line

  s_g(y) = [sigma_c(y),g(y)] in E_sign,
  pi_sign(s_g(y))=y.

The class map is the old genuine original sign-associated quotient,
not a separate trivial complex-line surrogate. We prove its Borel
measurability, the exact original Hermitian fibre norm |s_g(y)|=|g(y)|,
and its honest original physical-cover anti-invariant equivariant
function

  f_g(x) = chi_c(x)*g(pi_c(x)),
  f_g(x+delta) = -f_g(x).

The source constructs an ACTUAL equivalence of measurable BOREL
coefficient functions with measurable pointwise equivariant functions
on the original physical complex quotient. The inverse on this
POINTWISE measurable-function level is f -> f∘sigma_c.
This is well defined ONLY for pointwise functions, not for arbitrary
L2 a.e. classes: evaluating a class along the gauge sheet is invalid.

The old original Euclidean-area normalized-measure pushforward and
unitary ±1 sign give the exact integral equality for every measurable
coefficient g (including infinite integrals), and the required
factor TWO for unnormalized original physical Euclidean area.

This is not yet a Hilbert section space or an isometric equivalence
of almost-everywhere classes; those are later nontrivial producers.
In contrast to infinite-sheet or lower-dimensional selections,
the Borel section of THIS finite two-sheet cover has one HALF of
physical normalized area, a fact requiring its own measure proof.
No Lean/Lake/tests/CI/Actions or new branch.
All declarations are UNCOMPILED proof source candidates.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalBorelSectionPhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalBorelSectionPhysicalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalBorelSectionBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _

local instance originalBorelSectionBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

local instance originalBorelSectionTotalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinAssociatedTotal c a b hb) := borel _

local instance originalBorelSectionTotalBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinAssociatedTotal c a b hb) := ⟨rfl⟩

/-- The original physical associated sign-line section
constructed from its ACTUAL Borel physical-cover gauge and
an arbitrary pointwise coefficient function on the base. -/
noncomputable def originalSpinBorelGaugeSection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ) :
    OriginalSpinAssociatedSection c a b hb where
  toFun y := originalSpinAssociatedClass c a b hb
    (originalSpinBorelPhysicalLift c a b hb y) (g y)
  over y := by
    rw [originalSpinAssociatedProjection_class,
      originalSpinBorelPhysicalLift_over]

/-- Its ORIGINAL genuine complex-line total-space class
is BOREL measurable when the gauge coefficient is, since
the ACTUAL class map is continuous and the physical
covering gauge sigma_c is already independently Borel. -/
theorem originalSpinBorelGaugeSection_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    Measurable (originalSpinBorelGaugeSection c a b hb g).toFun :=
  (originalSpinAssociatedClass_continuous c a b hb).measurable.comp
    ((originalSpinBorelPhysicalLift_measurable c a b hb).prodMk hg)

/-- Crucial metric endpoint on the ACTUAL geometric
spin-associated quotient: in the measured Borel
physical gauge the intrinsic Hermitian fibre norm
is EXACTLY the absolute value of its coefficient. -/
theorem originalSpinBorelGaugeSection_norm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (y : OriginalSpinGeometricBase a b hb) :
    originalSpinAssociatedFibreNorm c a b hb
      ((originalSpinBorelGaugeSection c a b hb g).toFun y) =
      ‖g y‖ :=
  originalSpinAssociatedFibreNorm_class c a b hb
    (originalSpinBorelPhysicalLift c a b hb y) (g y)

/-- An associated Borel coefficient on the ORIGINAL base
pulls back to an ACTUAL pointwise deck-odd complex function
on the original physical double covering quotient:
  f_g(x)=chi_c(x)*g(pi_c(x)).
No parity Fourier coefficients enter this definition. -/
noncomputable def originalSpinBorelOddOfCoefficient
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ) :
    originalSpinOddFunctions c a b hb where
  val x := originalSpinBorelDeckSign c a b hb x *
    g (originalCoverPhysicalToBaseHom c a b hb x)
  property := by
    intro x
    dsimp only
    rw [originalCoverPhysicalToBase_deck_invariant,
      originalSpinBorelDeckSign_deck_odd]
    ring

theorem originalSpinBorelOddOfCoefficient_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    Measurable (originalSpinBorelOddOfCoefficient c a b hb g).val :=
  (originalSpinBorelDeckSign_measurable c a b hb).mul
    (hg.comp (originalCoverPhysicalToBaseHom_continuous c a b hb).measurable)

/-- On the ORIGINAL selected physical sheet, the
equivariant function evaluates to EXACTLY the base
spin-section coefficient: no sign or square root
of the covering area has been inserted. -/
theorem originalSpinBorelOddOfCoefficient_at_lift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinBorelOddOfCoefficient c a b hb g).val
      (originalSpinBorelPhysicalLift c a b hb y) = g y := by
  show originalSpinBorelDeckSign c a b hb (originalSpinBorelPhysicalLift c a b hb y) *
    g (originalCoverPhysicalToBaseHom c a b hb (originalSpinBorelPhysicalLift c a b hb y)) = g y
  rw [originalSpinBorelDeckSign_at_lift,
    originalSpinBorelPhysicalLift_over,one_mul]

/-- The Borel gauge section of the genuine line is
EXACTLY the OLD geometrically descended associated
section of its actual deck-odd covering function,
not a new standalone trivial-bundle section. -/
theorem originalSpinBorelGaugeSection_eq_originalDescent
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (y : OriginalSpinGeometricBase a b hb) :
    (originalSpinAssociatedSectionOfOdd c a b hb
      (originalSpinBorelOddOfCoefficient c a b hb g)).toFun y =
      (originalSpinBorelGaugeSection c a b hb g).toFun y := by
  have h := originalSpinAssociatedSectionOfOdd_at_cover c a b hb
    (originalSpinBorelOddOfCoefficient c a b hb g)
    (originalSpinBorelPhysicalLift c a b hb y)
  rw [originalSpinBorelPhysicalLift_over,
    originalSpinBorelOddOfCoefficient_at_lift] at h
  exact h

/-- Continuous or Borel scalar coefficients are measurable
for the ORIGINAL section norm; no arbitrary target
Quillen metric is imposed. -/
theorem originalSpinBorelGaugeSection_normSq_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    Measurable
      (originalSpinAssociatedSectionNormSq c a b hb
        (originalSpinBorelGaugeSection c a b hb g)) := by
  have heq :
      originalSpinAssociatedSectionNormSq c a b hb
        (originalSpinBorelGaugeSection c a b hb g) =
      fun y => ENNReal.ofReal (‖g y‖^2) := by
    funext y
    simp [originalSpinAssociatedSectionNormSq,
      originalSpinBorelGaugeSection_norm]
  rw [heq]
  exact ENNReal.measurable_ofReal.comp ((hg.norm).pow_const 2)

/-- Genuine original physical equivariant L2 integrand has
the SAME squared pointwise norm as the base coefficient
because the separately derived geometric deck sign is UNITARY. -/
theorem originalSpinBorelOddOfCoefficient_normSq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (x : OriginalSpinPhysicalCover c a b hb) :
    ‖(originalSpinBorelOddOfCoefficient c a b hb g).val x‖^2 =
      ‖g (originalCoverPhysicalToBaseHom c a b hb x)‖^2 := by
  unfold originalSpinBorelOddOfCoefficient
  rw [norm_mul,originalSpinBorelDeckSign_norm_one,one_mul]

/-- Normalized original Euclidean-cover area integral of
the BOREL equivariant physical function equals the TRUE
original base Hermitian sign-section integral, for ANY
measurable complex coefficient (possibly infinite norm). -/
theorem originalSpinBorelGauge_lintegral_normalized
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    (∫⁻ y, ENNReal.ofReal (‖g y‖^2)
      ∂flatComplexQuotientArea a b hb.ne') =
    (∫⁻ x,
      ENNReal.ofReal
        (‖(originalSpinBorelOddOfCoefficient c a b hb g).val x‖^2)
      ∂originalCoverPhysicalQuotientArea c a b hb) := by
  rw [originalCoverPhysicalToBase_lintegral_normalized
    c a b hb (fun y => ENNReal.ofReal (‖g y‖^2))
    ((ENNReal.measurable_ofReal.comp
      ((hg.norm).pow_const 2)).aemeasurable)]
  apply lintegral_congr
  intro x
  exact congrArg ENNReal.ofReal
    (originalSpinBorelOddOfCoefficient_normSq c a b hb g x).symm

/-- ORIGINAL PHYSICAL unnormalized Euclidean-cover area
contains TWO equally weighted sheets. The genuine odd
section integrand therefore has the correct factor 2:
this is proved by the original period-cell area pushforward,
not by prescribing a target determinant-line norm. -/
theorem originalSpinBorelGauge_lintegral_physical_factor_two
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    (∫⁻ x,
      ENNReal.ofReal
        (‖(originalSpinBorelOddOfCoefficient c a b hb g).val x‖^2)
      ∂originalCoverPhysicalEuclideanArea c a b hb) =
    (2 : ℝ≥0∞) *
      (∫⁻ y, ENNReal.ofReal (‖g y‖^2)
        ∂originalSpinBaseEuclideanArea a b hb) := by
  unfold originalCoverPhysicalEuclideanArea originalSpinBaseEuclideanArea
  simp only [lintegral_smul_measure,smul_eq_mul]
  rw [← originalSpinBorelGauge_lintegral_normalized c a b hb g hg]
  rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  norm_num
  ring

/-- A BOREL odd physical-cover function has measurable
coefficients in the actual geometric global gauge,
obtained by evaluating the pointwise function (not an
L2 equivalence class) on the TRUE Borel covering lift. -/
def originalSpinBorelCoefficientOfOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (y : OriginalSpinGeometricBase a b hb) : ℂ :=
  f.val (originalSpinBorelPhysicalLift c a b hb y)

theorem originalSpinBorelCoefficientOfOdd_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (hf : Measurable f.val) :
    Measurable (originalSpinBorelCoefficientOfOdd c a b hb f) :=
  hf.comp (originalSpinBorelPhysicalLift_measurable c a b hb)

/-- Actual lift of a pointwise odd physical function from
the Borel gauge coefficient reconstructs the SAME function
at EVERY physical point. The exact two-sheet classification,
not any Fourier L2 limit, proves the equality. -/
theorem originalSpinBorelOddOfCoefficient_left_inv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb) :
    originalSpinBorelOddOfCoefficient c a b hb
      (originalSpinBorelCoefficientOfOdd c a b hb f) = f := by
  apply Subtype.ext
  funext x
  let y := originalCoverPhysicalToBaseHom c a b hb x
  let q := originalSpinBorelPhysicalLift c a b hb y
  have hq : originalCoverPhysicalToBaseHom c a b hb q = y :=
    originalSpinBorelPhysicalLift_over c a b hb y
  obtain heq | hdeck :=
    (originalCoverPhysicalToBaseHom_fibre_exact
      c a b hb x q).mp (by rw [hq])
  · rw [heq]
    show originalSpinBorelDeckSign c a b hb q * f.val (originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb q)) = f.val q
    rw [hq]
    simp only [q, originalSpinBorelDeckSign_at_lift, one_mul]
  · have hsgn : originalSpinBorelDeckSign c a b hb x = -1 := by
      have hn : x ≠ q := by
        rw [hdeck]
        intro h
        have hd : originalCoverPhysicalDeckPoint c a b hb = 0 := by
          apply add_left_cancel (a := q)
          simpa only [add_zero] using h
        exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd
      have hl : originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb x) = q := rfl
      simp only [originalSpinBorelDeckSign, hl, hn, if_false]
    change originalSpinBorelDeckSign c a b hb x *
      f.val (originalSpinBorelPhysicalLift c a b hb y) = f.val x
    rw [hsgn,hdeck,f.property]
    ring

theorem originalSpinBorelOddOfCoefficient_right_inv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ) :
    originalSpinBorelCoefficientOfOdd c a b hb
      (originalSpinBorelOddOfCoefficient c a b hb g) = g := by
  funext y
  exact originalSpinBorelOddOfCoefficient_at_lift c a b hb g y

/-- The ACTUAL pointwise Borel equivariant physical functions
are mathematically equivalent to measurable coefficients
on the ORIGINAL elliptic base, with both directions proved
measurable. This is not yet a statement about L2 equivalence
classes or their completion. -/
noncomputable def originalSpinBorelOddMeasurableEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    {g : OriginalSpinGeometricBase a b hb → ℂ // Measurable g} ≃
      {f : originalSpinOddFunctions c a b hb // Measurable f.val} where
  toFun g :=
    ⟨originalSpinBorelOddOfCoefficient c a b hb g.val,
      originalSpinBorelOddOfCoefficient_measurable c a b hb g.val g.property⟩
  invFun f :=
    ⟨originalSpinBorelCoefficientOfOdd c a b hb f.val,
      originalSpinBorelCoefficientOfOdd_measurable c a b hb
        f.val f.property⟩
  left_inv := by
    intro g
    apply Subtype.ext
    exact originalSpinBorelOddOfCoefficient_right_inv c a b hb g.val
  right_inv := by
    intro f
    apply Subtype.ext
    exact originalSpinBorelOddOfCoefficient_left_inv c a b hb f.val

end ArithCoh.Jorgenson.ForwardFlatTorus
