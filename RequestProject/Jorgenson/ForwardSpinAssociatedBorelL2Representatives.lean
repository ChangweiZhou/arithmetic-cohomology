module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelL2Unitary
public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSections
public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSectionL2
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# J09d3b3a: EVERY associated-sign L² class has a genuine BOREL bundle section representative

An anti-invariant L2 Hilbert class is an AE equivalence class,
NOT an actual pointwise Borel function. In particular one cannot
take a raw pointwise equality f(y,true)=-f(y,false) for an
arbitrary Lp representative merely because the class is odd.

The old source constructs:
  * the true original sign-associated line E over
    B = C/(Z+tau Z), with intrinsic Hermitian norm;
  * an explicit Borel physical-cover gauge sigma:B->X;
  * pointwise Borel spin-associated sections
      s_g(y)=[sigma(y),g(y)];
  * the genuine Borel two-sheet measured space B×Bool;
  * its area-preserving sheet-flip L2 Hilbert isometry and
    the CLOSED anti-invariant submodule of all Lp classes.

Here the AE-representative gap is addressed CONSTRUCTIVELY.
Given ANY genuine associated-line odd L² class f, use
its Mathlib canonical measurable Lp representative and form

   oddify(f)(y,flag) =
       (f(y,flag)-f(y,!flag))/2.

This is a BOREL function and exactly anti-invariant pointwise,
regardless of the particular starting representative. Its
L² class is proven equal to f using the actual AE sheet-flip
identity on original measured Lp classes.

Define its original base gauge coefficient by
   g_f(y) = oddify(f)(y,false).
Then the true signed pair function
   (g_f(y),-g_f(y))
equals oddify(f) POINTWISE, and the independently constructed
original associated class
   y |-> [sigma_c(y),g_f(y)]
is BOREL and projects exactly to y on the ORIGINAL base.

Thus EVERY element of the genuine measurable sign-associated
L2 HILBERT subspace has a literal Borel section representative
of the ACTUAL original complex line. It is not merely an
uninterpreted odd Fourier sequence nor a prescribed eta norm.

The marginal of the two-sheet geometric area is proved to be
the actual normalized base Euclidean area. Together with
unitarity of the signs, this supplies the intrinsic norm
integral equality for Borel coefficients:

   ∫_(B×Bool) ‖(g(y),-g(y))‖² dμ_pair
     = ∫_B ‖g(y)‖² dμ_base
     = ∫_B ‖[sigma(y),g(y)]‖² dμ_base.

The further comparison between the NEW direct physical deck
Lp unitary and the OLD geometric deck unitary built through
Fourier-torus coordinates remains a separate compatibility
theorem; as do the closed associated-line Dolbeault adjoint
and the original Quillen metric normalization.

No Lean/Lake compilation/tests/CI/Actions or new branch.
UNCOMPILED source proof candidates only.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalRepCoverMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalRepBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _

local instance originalRepBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

local instance originalRepTotalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinAssociatedTotal c a b hb) := borel _

/-- The signed BOREL sheet representative of an original
measurable base coefficient g, as an ACTUAL complex function
on the geometric original B×Bool double cover. -/
def originalSpinBorelSignedPairCoefficient
    {a b : ℝ} {hb : 0 < b}
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (p : OriginalSpinGeometricBase a b hb × Bool) : ℂ :=
  if p.2 then -g p.1 else g p.1

theorem originalSpinBorelSignedPairCoefficient_measurable
    {a b : ℝ} {hb : 0 < b}
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    Measurable (originalSpinBorelSignedPairCoefficient (hb := hb) g) := by
  classical
  have hflag : MeasurableSet
    {p : OriginalSpinGeometricBase a b hb × Bool | p.2=true} :=
    measurable_snd (measurableSet_singleton true)
  convert Measurable.ite hflag
    (hg.comp measurable_fst).neg
    (hg.comp measurable_fst) using 1

theorem originalSpinBorelSignedPairCoefficient_odd
    {a b : ℝ} {hb : 0 < b}
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalSpinBorelSignedPairCoefficient (hb := hb) g
      (originalSpinBorelBoolFlip p) =
      -originalSpinBorelSignedPairCoefficient (hb := hb) g p := by
  rcases p with ⟨y,flag⟩
  cases flag <;> simp [originalSpinBorelSignedPairCoefficient,
    originalSpinBorelBoolFlip]

theorem originalSpinBorelSignedPairCoefficient_norm
    {a b : ℝ} {hb : 0 < b}
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    ‖originalSpinBorelSignedPairCoefficient (hb := hb) g p‖ =
      ‖g p.1‖ := by
  rcases p with ⟨y,flag⟩
  cases flag <;>
    simp [originalSpinBorelSignedPairCoefficient]

/-- The intrinsic original Hermitian gauge section norm integral
equals the actual original Borel two-sheet Euclidean L² norm,
because the true sign representation is unitary and the
two-sheet area has exactly the independently proved
original-base normalized Euclidean marginal. -/
theorem originalSpinBorelSignedPair_lintegral_eq_base
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    (∫⁻ p : OriginalSpinGeometricBase a b hb × Bool,
      ENNReal.ofReal
        (‖originalSpinBorelSignedPairCoefficient (hb := hb) g p‖^2)
      ∂originalSpinBorelTwoSheetMeasure c a b hb) =
    (∫⁻ y : OriginalSpinGeometricBase a b hb,
      ENNReal.ofReal (‖g y‖^2)
      ∂flatComplexQuotientArea a b hb.ne') := by
  simp_rw [originalSpinBorelSignedPairCoefficient_norm]
  let μ := originalSpinBorelTwoSheetMeasure c a b hb
  let ν := flatComplexQuotientArea a b hb.ne'
  have hMap := originalSpinBorelTwoSheetMeasure_base_marginal
    c a b hb
  have hmeas : Measurable (fun y : OriginalSpinGeometricBase a b hb =>
      ENNReal.ofReal (‖g y‖^2)) :=
    ENNReal.measurable_ofReal.comp ((hg.norm).pow_const 2)
  rw [← hMap, lintegral_map hmeas measurable_fst]

/-- Every measurable coefficient's genuine original sign-line
fibre metric square is exactly the literal scalar norm-square
appearing in the independent base Euclidean area integral. -/
theorem originalSpinBorelSignedPair_lintegral_eq_geometric_section
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : OriginalSpinGeometricBase a b hb → ℂ)
    (hg : Measurable g) :
    (∫⁻ p : OriginalSpinGeometricBase a b hb × Bool,
      ENNReal.ofReal
        (‖originalSpinBorelSignedPairCoefficient (hb := hb) g p‖^2)
      ∂originalSpinBorelTwoSheetMeasure c a b hb) =
    (∫⁻ y : OriginalSpinGeometricBase a b hb,
      originalSpinAssociatedSectionNormSq c a b hb
        (originalSpinBorelGaugeSection c a b hb g) y
      ∂flatComplexQuotientArea a b hb.ne') := by
  rw [originalSpinBorelSignedPair_lintegral_eq_base c a b hb g hg]
  apply lintegral_congr
  intro y
  simp [originalSpinAssociatedSectionNormSq,
    originalSpinBorelGaugeSection_norm]

/-- Turn ANY original measurable associated-section L²
EQUIVALENCE CLASS into a genuine pointwise Borel odd
representative, by symmetrizing its measurable canonical
Lp representative under the ACTUAL Borel physical sheet
flip. This is independent of Fourier series. -/
noncomputable def originalSpinAssociatedOddifyL2Representative
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb)
    (p : OriginalSpinGeometricBase a b hb × Bool) : ℂ :=
  (f.val p - f.val (originalSpinBorelBoolFlip p))/2

theorem originalSpinAssociatedOddifyL2Representative_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb) :
    Measurable (originalSpinAssociatedOddifyL2Representative
      c a b hb f) := by
  unfold originalSpinAssociatedOddifyL2Representative
  have hf : Measurable (f.val : OriginalSpinGeometricBase a b hb × Bool → ℂ) :=
    (Lp.stronglyMeasurable f.val).measurable
  exact (hf.sub
    (hf.comp (originalSpinBorelBoolFlipEquiv a b hb).measurable)).div_const 2

/-- The independently symmetrized measurable representative
is EXACTLY anti-invariant under sheet flip POINTWISE,
not only almost everywhere. This is the original sign
associated-line transition equation. -/
theorem originalSpinAssociatedOddifyL2Representative_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalSpinAssociatedOddifyL2Representative c a b hb f
      (originalSpinBorelBoolFlip p) =
    -originalSpinAssociatedOddifyL2Representative c a b hb f p := by
  unfold originalSpinAssociatedOddifyL2Representative
  rcases p with ⟨y,flag⟩
  cases flag <;> simp [originalSpinBorelBoolFlip]
  all_goals ring

/-- The pointwise Borel oddification of ANY original associated
L² class represents precisely that SAME class almost
everywhere. This is proved using the actual
L² sheet-flip antisymmetry field and Mathlib's genuine
Lp a.e. representative theorems, not pointwise equality
of arbitrary original representatives. -/
theorem originalSpinAssociatedOddifyL2Representative_ae_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb) :
    originalSpinAssociatedOddifyL2Representative c a b hb f
      =ᵐ[originalSpinBorelTwoSheetMeasure c a b hb] f.val := by
  have hFlip :=
    measureEquivL2_coeFn
      (originalSpinBorelBoolFlipEquiv a b hb)
      (originalSpinBorelBoolFlip_measurePreserving c a b hb) f.val
  have hNeg := Lp.coeFn_neg f.val
  have hOdd :
      (fun p => f.val (originalSpinBorelBoolFlip p))
        =ᵐ[originalSpinBorelTwoSheetMeasure c a b hb]
        (fun p => -f.val p) := by
    have heq : measureEquivL2 (originalSpinBorelBoolFlipEquiv a b hb)
        (originalSpinBorelBoolFlip_measurePreserving c a b hb) f.val = -f.val :=
      f.property
    rw [heq] at hFlip
    exact hFlip.symm.trans hNeg
  filter_upwards [hOdd] with p hp
  change (f.val p - f.val (originalSpinBorelBoolFlip p))/2 = f.val p
  rw [hp]
  ring

/-- The ORIGINAL elliptic-base complex scalar coefficient
of any associated-sign L² equivalence class is obtained
from its NEW, ACTUALLY MEASURABLE and EXACTLY odd
representative. Unlike evaluating the original f along
the gauge sheet, this is defined after the AE-safe
symmetrization construction. -/
noncomputable def originalSpinAssociatedL2BorelGaugeCoefficient
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb)
    (y : OriginalSpinGeometricBase a b hb) : ℂ :=
  originalSpinAssociatedOddifyL2Representative c a b hb f (y,false)

theorem originalSpinAssociatedL2BorelGaugeCoefficient_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb) :
    Measurable (originalSpinAssociatedL2BorelGaugeCoefficient c a b hb f) :=
  (originalSpinAssociatedOddifyL2Representative_measurable
    c a b hb f).comp
    (measurable_id.prodMk measurable_const)

/-- The actual original associated-sign L² class is represented
by the SIGNED BOREL gauge coefficient on BOTH genuine sheets.
The equality is POINTWISE for the symmetrized representative,
not a claim that an arbitrary L² function has meaningful values
along a null selector. -/
theorem originalSpinAssociatedL2_signedCoefficient_eq_oddify
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalSpinBorelSignedPairCoefficient
      (originalSpinAssociatedL2BorelGaugeCoefficient c a b hb f) p =
    originalSpinAssociatedOddifyL2Representative c a b hb f p := by
  rcases p with ⟨y,flag⟩
  cases flag with
  | false => rfl
  | true =>
      change -(originalSpinAssociatedOddifyL2Representative
        c a b hb f (y,false)) =
        originalSpinAssociatedOddifyL2Representative c a b hb f (y,true)
      exact (originalSpinAssociatedOddifyL2Representative_deck
        c a b hb f (y,false)).symm

/-- EVERY original measurable sign-associated L² Hilbert
class has a genuine BOREL measurable geometric line
SECTION representative s_g(y)=[sigma(y),g(y)] over
the actual elliptic base, with an actual Borel
coefficient g and the exact independent fibre norm. -/
noncomputable def originalSpinAssociatedL2BorelSectionRepresentative
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb) :
    OriginalSpinAssociatedSection c a b hb :=
  originalSpinBorelGaugeSection c a b hb
    (originalSpinAssociatedL2BorelGaugeCoefficient c a b hb f)

theorem originalSpinAssociatedL2BorelSectionRepresentative_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinAssociatedBorelSectionL2 c a b hb) :
    Measurable
      (originalSpinAssociatedL2BorelSectionRepresentative
        c a b hb f).toFun :=
  originalSpinBorelGaugeSection_measurable c a b hb _
    (originalSpinAssociatedL2BorelGaugeCoefficient_measurable
      c a b hb f)

end ArithCoh.Jorgenson.ForwardFlatTorus
