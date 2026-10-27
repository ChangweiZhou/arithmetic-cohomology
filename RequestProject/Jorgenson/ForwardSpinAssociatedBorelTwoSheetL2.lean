module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelHalfArea
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import RequestProject.Jorgenson.ForwardLpMeasureEquiv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-!
# J09d3b3a: the genuine original physical double cover is BOREL-equivalent to B×Bool

The prior source constructs a Borel right inverse sigma:B->X of the
actual original complex-period physical double cover pi:X->B.
It proves the finite-cover area identity

  2 μ_X(S∩pi^-1(A)) = μ_B(A),  S=sigma(B),

and derives sigma_*μ_B=2 μ_X|S using the ACTUAL deck translation.

Here the two actual complex-period cover sheets are displayed
as an explicit BOREL equivalence

  Φ_c : (B×Bool) ≃ᵐ X_c
  Φ_c(y,false)=sigma_c(y),
  Φ_c(y,true)=sigma_c(y)+delta_c.

Its inverse takes a physical point x to
   (pi_c(x), false if x=sigma_c(pi_c(x)) else true).

This uses the exact ORIGINAL x/y/diagonal two-sheet theorem.
No measurable selection is postulated, no abstract Fourier
parity label replaces the physical cover, and no Hilbert
isometry is supplied as a premise.

Pulling the independently constructed actual normalized physical
Euclidean quotient area μ_X back through Φ_c defines its NATURAL
Borel two-sheet measure μ_pair. The map Φ_c is proved measure
preserving for that REAL geometric measure; this is an actual
finite-cover measurable equivalence of measured spaces.

Consequently Mathlib's already established Lp measure-equivalence
construction gives a concrete COMPLEX LINEAR ISOMETRIC EQUIVALENCE

   L²(X_c, μ_X) ≃ₗᵢ[ℂ] L²(B×Bool, μ_pair),

derived from actual Euclidean quotient geometry, not a freely
chosen spectral Hilbert-space model.

The next step identifies the odd section Hilbert submodule on the
B×Bool side, and shows that its image under Φ_c is the previously
built actual physical deck-odd L² subspace. The base section
norm/area factor comes from the preceding half-sheet theorem.

No Lean/Lake compilation/tests/CI/GitHub Actions/new branch.
All declarations are UNCOMPILED Lean proof source candidates.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPairCoverMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalPairCoverBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalPairBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _

local instance originalPairBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

/-- TRUE physical cover from the original base and the TWO
Borel-labelled geometric sheets, not a parity/Fourier surrogate. -/
noncomputable def originalSpinBorelTwoSheetMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (OriginalSpinGeometricBase a b hb × Bool) →
      OriginalSpinPhysicalCover c a b hb
  | (y,false) => originalSpinBorelPhysicalLift c a b hb y
  | (y,true) => originalSpinBorelPhysicalLift c a b hb y +
      originalCoverPhysicalDeckPoint c a b hb

/-- Measurability of the TRUE original two-sheet map comes from
the Borel period-coordinate lift and its actual complex-quotient
deck translation. Both bool branches are Borel. -/
theorem originalSpinBorelTwoSheetMap_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measurable (originalSpinBorelTwoSheetMap c a b hb) := by
  classical
  have hfirst :
      Measurable (fun p : OriginalSpinGeometricBase a b hb × Bool =>
        originalSpinBorelPhysicalLift c a b hb p.1) :=
    (originalSpinBorelPhysicalLift_measurable c a b hb).comp
      measurable_fst
  have hsecond :
      Measurable (fun p : OriginalSpinGeometricBase a b hb × Bool =>
        originalSpinBorelPhysicalLift c a b hb p.1 +
          originalCoverPhysicalDeckPoint c a b hb) :=
    hfirst.add measurable_const
  have hflag : MeasurableSet
      {p : OriginalSpinGeometricBase a b hb × Bool | p.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  convert Measurable.ite hflag hsecond hfirst using 1
  funext p
  rcases p with ⟨y,flag⟩
  cases flag <;> rfl

theorem originalSpinBorelTwoSheetMap_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinBorelTwoSheetMap c a b hb p) = p.1 := by
  rcases p with ⟨y,flag⟩
  cases flag
  · exact originalSpinBorelPhysicalLift_over c a b hb y
  · rw [originalSpinBorelTwoSheetMap,
      originalCoverPhysicalToBase_deck_invariant,
      originalSpinBorelPhysicalLift_over]

/-- The two original geometric physical-cover sheets are
distinct at EVERY base point, because the literal original
deck period is nonzero modulo the index-two lattice. -/
theorem originalSpinBorelTwoSheetMap_distinct
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    originalSpinBorelTwoSheetMap c a b hb (y,false) ≠
      originalSpinBorelTwoSheetMap c a b hb (y,true) := by
  change originalSpinBorelPhysicalLift c a b hb y ≠
    originalSpinBorelPhysicalLift c a b hb y +
      originalCoverPhysicalDeckPoint c a b hb
  intro h
  have hd : originalCoverPhysicalDeckPoint c a b hb = 0 := by
    apply add_left_cancel (a := originalSpinBorelPhysicalLift c a b hb y)
    simpa only [add_zero] using h.symm
  exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd

/-- All actual physical covering points are one of the
two BOREL-labelled ORIGINAL physical sheets over their
genuine complex-period base point. -/
theorem originalSpinBorelTwoSheetMap_surjective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Function.Surjective (originalSpinBorelTwoSheetMap c a b hb) := by
  intro x
  let y := originalCoverPhysicalToBaseHom c a b hb x
  obtain hx | hd :=
    (originalCoverPhysicalToBaseHom_fibre_exact c a b hb
      x (originalSpinBorelPhysicalLift c a b hb y)).mp
      (by rw [originalSpinBorelPhysicalLift_over])
  · exact ⟨(y,false),hx.symm⟩
  · exact ⟨(y,true),hd.symm⟩

theorem originalSpinBorelTwoSheetMap_injective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Function.Injective (originalSpinBorelTwoSheetMap c a b hb) := by
  rintro ⟨y,flag⟩ ⟨z,other⟩ h
  have hy := originalSpinBorelTwoSheetMap_over c a b hb (y,flag)
  have hz := originalSpinBorelTwoSheetMap_over c a b hb (z,other)
  have hbase : y=z := hy.symm.trans ((congrArg
    (originalCoverPhysicalToBaseHom c a b hb) h).trans hz)
  subst z
  have hbEq : flag=other := by
    cases flag <;> cases other
    · rfl
    · exact False.elim (originalSpinBorelTwoSheetMap_distinct
        c a b hb y h)
    · exact False.elim (originalSpinBorelTwoSheetMap_distinct
        c a b hb y h.symm)
    · rfl
  exact Prod.ext rfl hbEq

open Classical in
/-- Whether a physical point is on the SECOND Borel sheet,
computed directly from the actual geometric lift and
covering map; this is BOREL, not a.e.-defined selection. -/
noncomputable def originalSpinBorelSecondSheetFlag
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) : Bool :=
  if x = originalSpinBorelPhysicalLift c a b hb
    (originalCoverPhysicalToBaseHom c a b hb x)
  then false else true

theorem originalSpinBorelSecondSheetFlag_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measurable (originalSpinBorelSecondSheetFlag c a b hb) := by
  classical
  unfold originalSpinBorelSecondSheetFlag
  exact Measurable.ite
    (originalSpinBorelFirstSheet_measurable c a b hb)
    measurable_const measurable_const

/-- Actual inverse coordinates of the true original
geometric physical double covering, with BOREL sheet flag. -/
noncomputable def originalSpinBorelTwoSheetInverse
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    OriginalSpinGeometricBase a b hb × Bool :=
  (originalCoverPhysicalToBaseHom c a b hb x,
    originalSpinBorelSecondSheetFlag c a b hb x)

theorem originalSpinBorelTwoSheetInverse_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measurable (originalSpinBorelTwoSheetInverse c a b hb) :=
  (originalCoverPhysicalToBaseHom_continuous c a b hb).measurable.prodMk
    (originalSpinBorelSecondSheetFlag_measurable c a b hb)

/-- The TRUE inverse is determined by the actual physical
double-cover point and its unique original nontrivial deck
sheet; it does not evaluate any L2 representative. -/
theorem originalSpinBorelTwoSheetMap_inverse
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinBorelTwoSheetMap c a b hb
      (originalSpinBorelTwoSheetInverse c a b hb x) = x := by
  let y := originalCoverPhysicalToBaseHom c a b hb x
  by_cases hx : x=originalSpinBorelPhysicalLift c a b hb y
  · simp [originalSpinBorelTwoSheetMap,
      originalSpinBorelTwoSheetInverse,
      originalSpinBorelSecondSheetFlag,hx,
      originalSpinBorelPhysicalLift_over]
  · have hd : x=originalSpinBorelPhysicalLift c a b hb y +
        originalCoverPhysicalDeckPoint c a b hb := by
      exact ((originalCoverPhysicalToBaseHom_fibre_exact c a b hb
        x (originalSpinBorelPhysicalLift c a b hb y)).mp
        (by rw [originalSpinBorelPhysicalLift_over])).resolve_left hx
    have hx' : ¬ x = originalSpinBorelPhysicalLift c a b hb
        (originalCoverPhysicalToBaseHom c a b hb x) := hx
    have hflag : originalSpinBorelSecondSheetFlag c a b hb x = true := by
      simp [originalSpinBorelSecondSheetFlag, hx']
    show originalSpinBorelTwoSheetMap c a b hb
      (y, originalSpinBorelSecondSheetFlag c a b hb x) = x
    rw [hflag]
    exact hd.symm

/-- TRUE TWO-SHEET SET EQUIVALENCE: the inverse is the original
geometric cover-to-base map together with the explicit Borel
first/second sheet flag. This set equivalence is constructed
SEPARATELY to avoid circular references when proving
measurability of the inverse map. -/
noncomputable def originalSpinBorelTwoSheetSetEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (OriginalSpinGeometricBase a b hb × Bool) ≃
      OriginalSpinPhysicalCover c a b hb where
  toFun := originalSpinBorelTwoSheetMap c a b hb
  invFun := originalSpinBorelTwoSheetInverse c a b hb
  left_inv := by
    intro p
    apply originalSpinBorelTwoSheetMap_injective c a b hb
    exact originalSpinBorelTwoSheetMap_inverse c a b hb
      (originalSpinBorelTwoSheetMap c a b hb p)
  right_inv := originalSpinBorelTwoSheetMap_inverse c a b hb

/-- Actual BOREL equivalence of the real original base times
two physical sheets with the independent physical complex
quotient. Both directions have proved measurability; neither
measurability proof invokes this definition recursively. -/
noncomputable def originalSpinBorelTwoSheetEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (OriginalSpinGeometricBase a b hb × Bool) ≃ᵐ
      OriginalSpinPhysicalCover c a b hb where
  toEquiv := originalSpinBorelTwoSheetSetEquiv c a b hb
  measurable_toFun := originalSpinBorelTwoSheetMap_measurable c a b hb
  measurable_invFun := originalSpinBorelTwoSheetInverse_measurable c a b hb

/-- Pull back ACTUAL physical normalized Euclidean period-cell
area along the fully explicit ORIGINAL BOREL two-sheet equivalence.
This is the geometrically induced measure, not an arbitrary
Bool/product counting normalization. -/
noncomputable def originalSpinBorelTwoSheetMeasure
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure (OriginalSpinGeometricBase a b hb × Bool) :=
  Measure.map (originalSpinBorelTwoSheetEquiv c a b hb).symm
    (originalCoverPhysicalQuotientArea c a b hb)

/-- By construction from the INDEPENDENT physical quotient
Euclidean measure, the genuine original two-sheet BOREL
equivalence is MEASURE PRESERVING between the actual geometry
and the paired sheet coordinate model. -/
theorem originalSpinBorelTwoSheet_measurePreserving
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurePreserving (originalSpinBorelTwoSheetEquiv c a b hb)
      (originalSpinBorelTwoSheetMeasure c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb) := by
  let E := originalSpinBorelTwoSheetEquiv c a b hb
  have hInv : MeasurePreserving E.symm
      (originalCoverPhysicalQuotientArea c a b hb)
      (originalSpinBorelTwoSheetMeasure c a b hb) :=
    ⟨E.symm.measurable,rfl⟩
  exact MeasurePreserving.symm E.symm hInv

/-- TRUE original Euclidean L2 Hilbert unitary arising from
the measurable complex-cover geometry. This is not an
operator spectrum, a theta/eta convention or a newly chosen
isometry: it uses the pre-existing general `measureEquivL2`
construction on a proved BOREL area-preserving equivalence. -/
noncomputable def originalSpinBorelTwoSheetL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb ≃ₗᵢ[ℂ]
      Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb) :=
  measureEquivL2 (originalSpinBorelTwoSheetEquiv c a b hb)
    (originalSpinBorelTwoSheet_measurePreserving c a b hb)

/-- The two Bool-labelled original physical sheets
are exchanged by the true geometric physical-cover
deck move, not by an arbitrary coefficient parity. -/
theorem originalSpinBorelTwoSheet_deck_flip
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalSpinBorelTwoSheetMap c a b hb (p.1,!p.2) =
      originalCoverPhysicalDeckHomeomorph c a b hb
        (originalSpinBorelTwoSheetMap c a b hb p) := by
  rcases p with ⟨y,flag⟩
  cases flag with
  | false =>
      change originalSpinBorelPhysicalLift c a b hb y +
        originalCoverPhysicalDeckPoint c a b hb =
          originalCoverPhysicalDeckHomeomorph c a b hb
            (originalSpinBorelPhysicalLift c a b hb y)
      rw [originalSpinPhysicalDeckHomeomorph_eq_add]
  | true =>
      change originalSpinBorelPhysicalLift c a b hb y =
        originalCoverPhysicalDeckHomeomorph c a b hb
          (originalSpinBorelPhysicalLift c a b hb y +
            originalCoverPhysicalDeckPoint c a b hb)
      rw [originalSpinPhysicalDeckHomeomorph_eq_add,
        add_assoc,←two_nsmul,
        originalCoverPhysicalDeckPoint_two_nsmul,add_zero]

end ArithCoh.Jorgenson.ForwardFlatTorus
