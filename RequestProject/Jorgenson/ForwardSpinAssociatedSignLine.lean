module

public import RequestProject.Jorgenson.ForwardSpinPhysicalCoverCarrier

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalExactTwoSheets
public import Mathlib.Data.Quot
public import Mathlib.Tactic.Ring

/-!
# ORIGINAL flat spin sign line: associated deck quotient, not a Fourier surrogate

The preceding module constructs the original complex-geometric
physical covering P_c : X_c -> X_base directly from the ORIGINAL
period lattices, proves P_c is onto, and proves that its fibres
consist of EXACTLY x and x+deck. The physical deck translation
is nontrivial and has square one.

The genuine flat sign-associated line is therefore the quotient
of the ACTUAL geometric cover product X_c × C by the involution

    (x,v)  ->  (x+deck, -v).

This source constructs that quotient explicitly as a Setoid on
the concrete physical complex-period quotient, not as an axiom
or Fourier L2 parity field.

The associated bundle projection to the ORIGINAL base complex
quotient is descended from the proved true 2-sheet map. Each
geometric fibre is shown to admit a UNIQUE C-coordinate after
choosing any covering point x over its base: no extra sheet,
nonzero deck fixed point, or artificial two-dimensional fibre.

This is an honest set-theoretic associated sign-line total space
with original geometric base and exact fibres. Continuous/smooth
local trivializations, L2 sections and first-order spin operators
remain separate producers; do not call this a completed topological
vector bundle until those are constructed.

Uncompiled Lean proof candidates; NO Lean/Lake/CI/new branch.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The nontrivial sign action on the ORIGINAL covering product:
deck translation on the true physical complex quotient and
negative sign on the genuine one-dimensional complex fibre. -/
def originalSpinAssociatedFlip
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinPhysicalCover c a b hb × ℂ) :
    OriginalSpinPhysicalCover c a b hb × ℂ :=
  (p.1 + originalCoverPhysicalDeckPoint c a b hb, -p.2)

/-- The associated sign action is genuinely of ORDER TWO:
the proof invokes the already established exact deck torsion,
not an assumed representation property. -/
theorem originalSpinAssociatedFlip_involutive
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinPhysicalCover c a b hb × ℂ) :
    originalSpinAssociatedFlip c a b hb
      (originalSpinAssociatedFlip c a b hb p) = p := by
  rcases p with ⟨x,v⟩
  dsimp [originalSpinAssociatedFlip]
  have hd :=
    originalCoverPhysicalDeckPoint_two_nsmul c a b hb
  apply Prod.ext
  · change x + originalCoverPhysicalDeckPoint c a b hb +
      originalCoverPhysicalDeckPoint c a b hb = x
    rw [add_assoc,← two_nsmul,hd,add_zero]
  · simp

/-- Two original physical cover/fibre points are sign-associated
iff they are the same point or differ by the actual deck
translation together with a negative complex scalar. -/
def originalSpinAssociatedRel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p q : OriginalSpinPhysicalCover c a b hb × ℂ) : Prop :=
  q=p ∨ q=originalSpinAssociatedFlip c a b hb p

theorem originalSpinAssociatedRel_refl
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinPhysicalCover c a b hb × ℂ) :
    originalSpinAssociatedRel c a b hb p p :=
  Or.inl rfl

theorem originalSpinAssociatedRel_symm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p q : OriginalSpinPhysicalCover c a b hb × ℂ)
    (h : originalSpinAssociatedRel c a b hb p q) :
    originalSpinAssociatedRel c a b hb q p := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [h,originalSpinAssociatedFlip_involutive]

theorem originalSpinAssociatedRel_trans
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p q r : OriginalSpinPhysicalCover c a b hb × ℂ)
    (hpq : originalSpinAssociatedRel c a b hb p q)
    (hqr : originalSpinAssociatedRel c a b hb q r) :
    originalSpinAssociatedRel c a b hb p r := by
  rcases hpq with hpq | hpq
  · simpa only [hpq] using hqr
  · rcases hqr with hqr | hqr
    · right; exact hqr.trans hpq
    · left
      rw [hqr,hpq,originalSpinAssociatedFlip_involutive]

/-- The actual geometric Z/2 deck/sign quotient equivalence,
built from an explicitly proven order-two action. -/
def originalSpinAssociatedSetoid
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Setoid (OriginalSpinPhysicalCover c a b hb × ℂ) where
  r := originalSpinAssociatedRel c a b hb
  iseqv := {
    refl := originalSpinAssociatedRel_refl c a b hb
    symm := fun {p q} h => originalSpinAssociatedRel_symm c a b hb p q h
    trans := fun {p q r} hpq hqr =>
      originalSpinAssociatedRel_trans c a b hb p q r hpq hqr
  }

/-- TRUE sign-associated total space over the ORIGINAL geometric
base, not a restatement of the shifted Fourier coefficient space. -/
def OriginalSpinAssociatedTotal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :=
  Quotient (originalSpinAssociatedSetoid c a b hb)

/-- A geometric spin total-space class represented by the
original physical covering point x and complex fibre coordinate v. -/
def originalSpinAssociatedClass
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) (v : ℂ) :
    OriginalSpinAssociatedTotal c a b hb :=
  Quotient.mk (originalSpinAssociatedSetoid c a b hb) (x,v)

/-- The original physical deck translation maps to the same
geometric BASE point, as required for the associated quotient
projection. Derived directly from exact kernel. -/
theorem originalCoverPhysicalToBase_deck_invariant
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalCoverPhysicalToBaseHom c a b hb
      (x+originalCoverPhysicalDeckPoint c a b hb) =
    originalCoverPhysicalToBaseHom c a b hb x := by
  rw [map_add]
  have hd :
      originalCoverPhysicalToBaseHom c a b hb
        (originalCoverPhysicalDeckPoint c a b hb) = 0 :=
    (originalCoverPhysicalToBaseHom_kernel_exact c a b hb
      (originalCoverPhysicalDeckPoint c a b hb)).mpr
        (Or.inr rfl)
  rw [hd,add_zero]

/-- The associated sign-line projection is a genuine map to the
ORIGINAL complex-period base quotient. Its well-definedness
uses the physically proved deck invariance, not a free fibre map. -/
def originalSpinAssociatedProjection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinAssociatedTotal c a b hb →
      OriginalSpinGeometricBase a b hb :=
  Quotient.lift (fun p =>
    originalCoverPhysicalToBaseHom c a b hb p.1)
    (by
      intro p q hpq
      rcases hpq with hpq | hpq
      · rw [hpq]
      · rw [hpq]
        exact (originalCoverPhysicalToBase_deck_invariant
          c a b hb p.1).symm)

/-- The projection of each original class is the true physical
cover-to-base quotient map evaluated at its covering coordinate. -/
theorem originalSpinAssociatedProjection_class
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) (v : ℂ) :
    originalSpinAssociatedProjection c a b hb
      (originalSpinAssociatedClass c a b hb x v) =
    originalCoverPhysicalToBaseHom c a b hb x :=
  rfl

/-- The original two sheets differ in the sign fibre:
the class [x+deck,-v] is EXACTLY [x,v]. -/
theorem originalSpinAssociatedClass_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) (v : ℂ) :
    originalSpinAssociatedClass c a b hb
        (x+originalCoverPhysicalDeckPoint c a b hb) (-v) =
      originalSpinAssociatedClass c a b hb x v :=
  (Quotient.sound
    (show originalSpinAssociatedRel c a b hb
      (x,v) (x+originalCoverPhysicalDeckPoint c a b hb,-v)
      from Or.inr rfl)).symm

/-- A fixed original covering point x supplies an INJECTIVE
coordinate in its associated fibre. The second relation branch
cannot identify (x,v) and (x,w), because the geometric deck
point is NONZERO. -/
theorem originalSpinAssociatedClass_injective_at
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    Function.Injective (originalSpinAssociatedClass c a b hb x) := by
  intro v w h
  have hrel :
      originalSpinAssociatedRel c a b hb (x,v) (x,w) :=
    Quotient.exact h
  rcases hrel with hrel | hrel
  · have hw := congrArg Prod.snd hrel
    exact hw.symm
  · have hx := congrArg Prod.fst hrel
    have hz : originalCoverPhysicalDeckPoint c a b hb = 0 := by
      apply add_left_cancel (a := x)
      simpa [originalSpinAssociatedFlip] using hx.symm
    exact (originalCoverPhysicalDeckPoint_ne_zero c a b hb hz).elim

/-- Every class over P(x) has a representative AT THE GIVEN x,
even if it was originally represented on the opposite physical
deck sheet. Its complex coordinate is unique. Consequently the
associated quotient has a genuinely one-dimensional fibre. -/
theorem originalSpinAssociatedFiber_existsUnique
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb)
    (t : OriginalSpinAssociatedTotal c a b hb)
    (ht : originalSpinAssociatedProjection c a b hb t =
      originalCoverPhysicalToBaseHom c a b hb x) :
    ∃! v : ℂ,
      originalSpinAssociatedClass c a b hb x v = t := by
  let p := Quotient.out t
  have hp :
      originalSpinAssociatedClass c a b hb p.1 p.2 = t :=
    Quotient.out_eq t
  have hbase :
      originalCoverPhysicalToBaseHom c a b hb p.1 =
      originalCoverPhysicalToBaseHom c a b hb x := by
    rw [← originalSpinAssociatedProjection_class c a b hb p.1 p.2,
      hp]
    exact ht
  obtain (hEq | hDeck) :=
    (originalCoverPhysicalToBaseHom_fibre_exact
      c a b hb p.1 x).mp hbase
  · have hrep :
        originalSpinAssociatedClass c a b hb x p.2 = t := by
      rw [hEq] at hp
      exact hp
    refine ⟨p.2,hrep,?_⟩
    intro v hv
    exact (originalSpinAssociatedClass_injective_at
      c a b hb x) (hv.trans hrep.symm)
  · have hrep :
        originalSpinAssociatedClass c a b hb x (-p.2)=t := by
      calc
        originalSpinAssociatedClass c a b hb x (-p.2) =
            originalSpinAssociatedClass c a b hb
              (x + originalCoverPhysicalDeckPoint c a b hb) p.2 := by
          simpa only [neg_neg] using
            (originalSpinAssociatedClass_deck c a b hb x (-p.2)).symm
        _ = t := by simpa only [hDeck] using hp
    refine ⟨-p.2,hrep,?_⟩
    intro v hv
    exact (originalSpinAssociatedClass_injective_at
      c a b hb x) (hv.trans hrep.symm)

end ArithCoh.Jorgenson.ForwardFlatTorus
