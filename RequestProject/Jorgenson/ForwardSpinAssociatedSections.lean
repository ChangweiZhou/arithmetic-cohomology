module

public import RequestProject.Jorgenson.ForwardSpinAssociatedSignLine
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring

/-!
# Original spin-associated line SECTIONS versus geometric deck-odd functions

Previous module constructed the ACTUAL sign-associated total space

  (X_cover × C) / ((x,v) ~ (x+deck,-v))

over the ORIGINAL complex-period base torus, proving every fibre
has a unique complex coordinate at any chosen physical cover point.

Here we construct:
1. The linear space of all genuinely deck-odd complex functions on
   the ORIGINAL physical quotient X_cover (not Fourier sequences).
2. Actual sections of the associated sign-line projection
   (defined as fibre-preserving maps of the ORIGINAL base).
3. An explicit section from any deck-odd function, independent of
   which original physical sheet is chosen over the base point.
4. In the opposite direction, the UNIQUE odd function obtained
   by evaluating a section in the physical cover fibre coordinate.
5. The two maps are inverses: an honest equivalence of the
   set-theoretic associated sections and equivariant functions.

This realizes the original spin line's section descent mechanism
rather than assuming spin section/Fourier correspondence. It is
intentionally SET-LEVEL: neither a continuous line-bundle atlas,
smooth/holomorphic sections nor the L2 measure on sections is
silently claimed. Those remain geometric J09d2/J09d3 tasks.

Uncompiled Lean proof candidates. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- GENUINE deck-odd functions on the PHYSICAL covering quotient,
with exact original translation rather than an imposed Fourier
parity condition. They form a complex submodule of all functions. -/
def originalSpinOddFunctions
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ (OriginalSpinPhysicalCover c a b hb → ℂ) where
  carrier := {f | ∀ x, f (x+originalCoverPhysicalDeckPoint c a b hb) = -f x}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro f g hf hg x
    change f (x+originalCoverPhysicalDeckPoint c a b hb) +
      g (x+originalCoverPhysicalDeckPoint c a b hb) = -(f x+g x)
    rw [hf x,hg x]
    ring
  smul_mem' := by
    intro u f hf x
    change u*f (x+originalCoverPhysicalDeckPoint c a b hb) =
      -(u*f x)
    rw [hf x]
    ring

/-- A genuine SET-THEORETIC section of the original sign-associated
geometric total space: its projection is the identity on the
original BASE complex-period quotient. -/
structure OriginalSpinAssociatedSection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) where
  toFun : OriginalSpinGeometricBase a b hb →
    OriginalSpinAssociatedTotal c a b hb
  over : ∀ y, originalSpinAssociatedProjection c a b hb (toFun y)=y

/-- A chosen original physical cover sheet over each base point
exists because SURJECTIVITY was proved from the actual primitive
period matrices; no independent global section is assumed
continuous. -/
noncomputable def originalSpinChoosePhysicalLift
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    OriginalSpinPhysicalCover c a b hb :=
  Classical.choose (originalCoverPhysicalToBaseHom_surjective c a b hb y)

theorem originalSpinChoosePhysicalLift_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinChoosePhysicalLift c a b hb y) = y :=
  Classical.choose_spec
    (originalCoverPhysicalToBaseHom_surjective c a b hb y)

/-- Original deck-odd functions descend to the ACTUAL associated
sign line. The complex scalar changes sign automatically if
the chosen physical cover sheet changes. -/
noncomputable def originalSpinAssociatedSectionOfOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb) :
    OriginalSpinAssociatedSection c a b hb where
  toFun y :=
    originalSpinAssociatedClass c a b hb
      (originalSpinChoosePhysicalLift c a b hb y)
      (f.val (originalSpinChoosePhysicalLift c a b hb y))
  over y := by
    rw [originalSpinAssociatedProjection_class,
      originalSpinChoosePhysicalLift_over]

/-- Crucial independence-of-lift formula: evaluating the
section obtained from a physical odd function at P(x) gives
exactly the associated geometric class [x,f(x)] at ANY physical
cover point x, not only at the arbitrarily chosen lift. -/
theorem originalSpinAssociatedSectionOfOdd_at_cover
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) :
    (originalSpinAssociatedSectionOfOdd c a b hb f).toFun
      (originalCoverPhysicalToBaseHom c a b hb x) =
    originalSpinAssociatedClass c a b hb x (f.val x) := by
  let y := originalCoverPhysicalToBaseHom c a b hb x
  let q := originalSpinChoosePhysicalLift c a b hb y
  have hq : originalCoverPhysicalToBaseHom c a b hb q =
      originalCoverPhysicalToBaseHom c a b hb x := by
    exact originalSpinChoosePhysicalLift_over c a b hb y
  obtain h | h :=
    (originalCoverPhysicalToBaseHom_fibre_exact c a b hb q x).mp hq
  · change originalSpinAssociatedClass c a b hb q (f.val q) =
      originalSpinAssociatedClass c a b hb x (f.val x)
    rw [h]
  · change originalSpinAssociatedClass c a b hb q (f.val q) =
      originalSpinAssociatedClass c a b hb x (f.val x)
    rw [h,f.property x]
    exact originalSpinAssociatedClass_deck c a b hb x (f.val x)

/-- Every associated section has a UNIQUE evaluation coordinate
at the given ACTUAL physical covering point x. The source is
the independently proved original one-dimensional fibre theorem. -/
noncomputable def originalSpinAssociatedSectionCoordinate
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) : ℂ :=
  Classical.choose
    (originalSpinAssociatedFiber_existsUnique c a b hb x
      (s.toFun (originalCoverPhysicalToBaseHom c a b hb x))
      (s.over _))

theorem originalSpinAssociatedSectionCoordinate_spec
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinAssociatedClass c a b hb x
      (originalSpinAssociatedSectionCoordinate c a b hb s x) =
        s.toFun (originalCoverPhysicalToBaseHom c a b hb x) :=
  (Classical.choose_spec
    (originalSpinAssociatedFiber_existsUnique c a b hb x
      (s.toFun (originalCoverPhysicalToBaseHom c a b hb x))
      (s.over _))).1

/-- The ACTUAL associated section coordinates necessarily change
sign under the original nonidentity physical deck translation.
This is PROVED via the quotient sign action and uniqueness of
the genuine associated fibre, not imposed as an input. -/
theorem originalSpinAssociatedSectionCoordinate_deck_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinAssociatedSectionCoordinate c a b hb s
      (x+originalCoverPhysicalDeckPoint c a b hb) =
      -originalSpinAssociatedSectionCoordinate c a b hb s x := by
  let d := originalCoverPhysicalDeckPoint c a b hb
  let f := originalSpinAssociatedSectionCoordinate c a b hb s
  have hx := originalSpinAssociatedSectionCoordinate_spec c a b hb s x
  have hdx := originalSpinAssociatedSectionCoordinate_spec c a b hb s (x+d)
  have hbase := originalCoverPhysicalToBase_deck_invariant c a b hb x
  have htarget :
      originalSpinAssociatedClass c a b hb (x+d) (f (x+d)) =
      originalSpinAssociatedClass c a b hb (x+d) (-f x) := by
    calc
      _ = s.toFun (originalCoverPhysicalToBaseHom c a b hb (x+d)) := hdx
      _ = s.toFun (originalCoverPhysicalToBaseHom c a b hb x) := by
        rw [hbase]
      _ = originalSpinAssociatedClass c a b hb x (f x) := hx.symm
      _ = originalSpinAssociatedClass c a b hb (x+d) (-f x) :=
        (originalSpinAssociatedClass_deck c a b hb x (f x)).symm
  exact (originalSpinAssociatedClass_injective_at c a b hb (x+d)) htarget

/-- Every TRUE associated section therefore determines an actual
original-cover deck-odd function, with no free equivariance data. -/
noncomputable def originalSpinOddOfAssociatedSection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb) :
    originalSpinOddFunctions c a b hb :=
  ⟨originalSpinAssociatedSectionCoordinate c a b hb s,
    originalSpinAssociatedSectionCoordinate_deck_odd c a b hb s⟩

/-- Starting from an original odd physical-cover function and
descending/reevaluating through the genuine sign-associated
geometric line gives EXACTLY that original function. -/
theorem originalSpinOdd_associated_left_inverse
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinOddFunctions c a b hb) :
    originalSpinOddOfAssociatedSection c a b hb
      (originalSpinAssociatedSectionOfOdd c a b hb f) = f := by
  apply Subtype.ext
  funext x
  have hco := originalSpinAssociatedSectionCoordinate_spec c a b hb
    (originalSpinAssociatedSectionOfOdd c a b hb f) x
  rw [originalSpinAssociatedSectionOfOdd_at_cover] at hco
  exact (originalSpinAssociatedClass_injective_at c a b hb x) hco

/-- Conversely, starting from an ACTUAL section over the original
base and reconstructing it via deck-odd physical-cover coordinates
does not change the original sign-associated geometric section. -/
theorem originalSpinOdd_associated_right_inverse
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinAssociatedSection c a b hb) :
    originalSpinAssociatedSectionOfOdd c a b hb
      (originalSpinOddOfAssociatedSection c a b hb s) = s := by
  cases s with
  | mk f hf =>
      have hfun : (originalSpinAssociatedSectionOfOdd c a b hb
          (originalSpinOddOfAssociatedSection c a b hb ⟨f,hf⟩)).toFun = f := by
        funext y
        let x := originalSpinChoosePhysicalLift c a b hb y
        have hx := originalSpinChoosePhysicalLift_over c a b hb y
        have heq := originalSpinAssociatedSectionCoordinate_spec
          c a b hb ⟨f,hf⟩ x
        change originalSpinAssociatedClass c a b hb x
          (originalSpinAssociatedSectionCoordinate c a b hb ⟨f,hf⟩ x) =
            f (originalCoverPhysicalToBaseHom c a b hb x) at heq
        rw [hx] at heq
        exact heq
      generalize originalSpinAssociatedSectionOfOdd c a b hb
        (originalSpinOddOfAssociatedSection c a b hb ⟨f,hf⟩) = S at hfun ⊢
      cases S with
      | mk g hg =>
        subst hfun
        rfl

/-- ORIGINAL-OBJECT set equivalence between spin sign-associated
geometric sections over the base and true deck-odd FUNCTIONS on
the physical two-sheeted covering quotient. The next frontier is
to upgrade this source result to CONTINUOUS/SMOOTH and L² sections,
then prove the closed Dolbeault/Dirac graph comparison. -/
noncomputable def originalSpinAssociatedSections_equiv_oddFunctions
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinAssociatedSection c a b hb ≃
      originalSpinOddFunctions c a b hb where
  toFun := originalSpinOddOfAssociatedSection c a b hb
  invFun := originalSpinAssociatedSectionOfOdd c a b hb
  left_inv := originalSpinOdd_associated_right_inverse c a b hb
  right_inv := originalSpinOdd_associated_left_inverse c a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
