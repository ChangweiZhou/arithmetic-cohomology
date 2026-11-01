module

public import RequestProject.Jorgenson.ForwardSpinCoverExactDeckKernel
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalQuotient
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalBaseProjection
public import RequestProject.Jorgenson.ForwardFlatTorusComplexQuotient
public import RequestProject.Jorgenson.ForwardFlatTorusPeriodCell
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# The genuine PHYSICAL COMPLEX covering quotient -> original base quotient

The previous source proves the literal period-coordinate x/y/diagonal
map is surjective and has EXACT kernel {0, deck half-turn}. The
physical covering quotient was separately constructed as
C/(Z*L+Z*L*tau') with its actual Euclidean complex periods.
The base is the OLD original C/(Z+Z*tau).

Here these independent geometric objects are finally compared:
  P_phys : C/Lambda_cover ->+ C/Lambda_base
sends the ACTUAL complex-plane class [z]_cover to [z]_base.
This is proved from the genuine original complex period-coordinate
identities, not imposed as a theorem hypothesis.

The kernel is exactly {0, [deck shift]}, with deck shift 1 or tau,
and it has exactly TWO elements, because the nonidentity class
has order two. Every original base point has a physical cover
preimage, and the full fibre is x and x+deck.

This closes the geometrical exact-two-sheet BASE QUOTIENT cut
at source level. Proving a topological covering-space local
trivialization, or constructing the associated spin line and
its L2 section measure, remains separate.

UNCOMPILED LEAN SOURCE CANDIDATE. No Lean/Lake/CI/new branch.
-/

@[expose] public noncomputable section

open Set
namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The physical ORIGINAL cover period map is onto the literal
complex covering plane because its primitive period length is >0
and the reduced original period chart is a homeomorphism. -/
theorem originalCoverPhysicalPeriodCoordinatePi_surjective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Function.Surjective (originalCoverPhysicalPeriodCoordinatePi c a b) := by
  intro z
  let A := ForwardElliptic.originalCoverReducedA c a
  let B := ForwardElliptic.originalCoverReducedB c b
  let hB := (ForwardElliptic.originalCoverReducedB_pos c b hb).ne'
  let L := originalCoverPhysicalLength c
  have hL : (L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (originalCoverPhysicalLength_pos c).ne'
  obtain ⟨v,hv⟩ :=
    (flatPeriodCoordinatePiHomeomorph A B hB).surjective (z/(L:ℂ))
  refine ⟨v,?_⟩
  change flatPeriodCoordinatePi A B v = z/(L:ℂ) at hv
  change (L : ℂ)*flatPeriodCoordinatePi A B v = z
  rw [hv,mul_div_cancel₀ _ hL]

/-- The original real primitive-period integer matrix is the
EXACT base quotient map at the physical complex-plane point z,
not merely a cover Fourier eigenindex substitution. -/
theorem originalCoverPhysical_baseCoordinates_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (z : ℂ) :
    originalCoverToBaseTorusHom c
      (originalCoverPhysicalCoordinatesHom c a b hb z) =
        flatComplexCoordinatesHom a b hb.ne' z := by
  obtain ⟨v,rfl⟩ :=
    originalCoverPhysicalPeriodCoordinatePi_surjective c a b hb z
  let w : Fin 2 → ℝ :=
    ![originalCoverBaseRealX c (v 0) (v 1),
      originalCoverBaseRealY c (v 0) (v 1)]
  have hplane :
      originalCoverPhysicalPeriodCoordinatePi c a b v =
        flatPeriodCoordinatePi a b w := by
    dsimp [w,originalCoverPhysicalPeriodCoordinatePi,
      flatPeriodCoordinatePi]
    exact originalCoverPhysicalBasePlane_factor
      c a b (v 0) (v 1)
  calc
    originalCoverToBaseTorusHom c
        (originalCoverPhysicalCoordinatesHom c a b hb
          (originalCoverPhysicalPeriodCoordinatePi c a b v)) =
      originalCoverToBaseTorusHom c (flatUnitProjection v) := by
        rw [originalCoverPhysicalCoordinates_period_map]
    _ = flatUnitProjection w := by
        cases c <;>
          funext i <;> fin_cases i <;>
          simp [w,originalCoverToBaseTorusHom,
            originalCoverBaseRealX,originalCoverBaseRealY,
            flatUnitProjection,AddCircle.coe_add,two_nsmul,two_mul]
    _ = flatComplexCoordinatesHom a b hb.ne'
          (flatPeriodCoordinatePi a b w) :=
        (flatComplexCoordinates_period_map a b hb.ne' w).symm
    _ = flatComplexCoordinatesHom a b hb.ne'
          (originalCoverPhysicalPeriodCoordinatePi c a b v) := by
            rw [hplane]

/-- The independently ORIGINAL base quotient C/(Z+tau Z),
NOT an abstract torus chosen to fit the covering index, receives
a canonical map from the literal physical index-two cover quotient. -/
def originalCoverPhysicalToBaseHom
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) →+
      (ℂ ⧸ flatComplexPeriodLattice a b hb.ne') where
  toFun z :=
    (flatComplexQuotientEquiv a b hb.ne').symm
      (originalCoverToBaseTorusHom c
        (originalCoverPhysicalQuotientEquiv c a b hb z))
  map_zero' := by simp
  map_add' := by
    intro z w
    simp [map_add]

/-- On ACTUAL complex-plane quotient representatives, the map
is the obvious physical two-sheeted covering [z] -> [z].
The proof uses the original complex coordinate factorization. -/
theorem originalCoverPhysicalToBaseHom_mk
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) (z : ℂ) :
    originalCoverPhysicalToBaseHom c a b hb
        (QuotientAddGroup.mk z) =
      (QuotientAddGroup.mk z :
        ℂ ⧸ flatComplexPeriodLattice a b hb.ne') := by
  apply (flatComplexQuotientEquiv a b hb.ne').injective
  change (flatComplexQuotientEquiv a b hb.ne')
    ((flatComplexQuotientEquiv a b hb.ne').symm
      (originalCoverToBaseTorusHom c
        (originalCoverPhysicalQuotientEquiv c a b hb (QuotientAddGroup.mk z)))) = _
  rw [AddEquiv.apply_symm_apply]
  change originalCoverToBaseTorusHom c
      (originalCoverPhysicalCoordinatesHom c a b hb z) =
    flatComplexCoordinatesHom a b hb.ne' z
  exact originalCoverPhysical_baseCoordinates_eq c a b hb z

/-- The original physical cover-to-base morphism is SURJECTIVE,
derived from the explicit base torus halving formulas and the
independently proved geometric quotient coordinate equivalences. -/
theorem originalCoverPhysicalToBaseHom_surjective
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Function.Surjective (originalCoverPhysicalToBaseHom c a b hb) := by
  intro z
  let E := originalCoverPhysicalQuotientEquiv c a b hb
  let B := flatComplexQuotientEquiv a b hb.ne'
  obtain ⟨q,hq⟩ :=
    originalCoverToBaseTorusHom_surjective c (B z)
  obtain ⟨x,hx⟩ := E.surjective q
  refine ⟨x,?_⟩
  apply B.injective
  change B (B.symm (originalCoverToBaseTorusHom c (E x))) = B z
  rw [B.apply_symm_apply,hx,hq]

/-- This is the TRUE NONZERO deck point in the ORIGINAL physical
complex-period quotient: the original spatial period 1 (x/diagonal)
or tau (y), viewed modulo the index-two cover period lattice. -/
def originalCoverPhysicalDeckPoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb :=
  QuotientAddGroup.mk (originalCoverPhysicalDeckDisplacement c a b)

theorem originalCoverPhysicalDeckPoint_coordinates
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalQuotientEquiv c a b hb
      (originalCoverPhysicalDeckPoint c a b hb) =
      originalCoverDeckHalfTurn c :=
  originalCoverPhysicalDeckCoordinate_eq_halfTurn c a b hb

/-- The actual physical deck point is nontrivial and its
double is the zero original covering-period lattice class. -/
theorem originalCoverPhysicalDeckPoint_ne_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalDeckPoint c a b hb ≠ 0 := by
  intro h
  have hc := congrArg (originalCoverPhysicalQuotientEquiv c a b hb) h
  rw [originalCoverPhysicalDeckPoint_coordinates,map_zero] at hc
  exact originalCoverDeckHalfTurn_ne_zero c hc

theorem originalCoverPhysicalDeckPoint_two_nsmul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (2:ℕ) • originalCoverPhysicalDeckPoint c a b hb = 0 := by
  apply (originalCoverPhysicalQuotientEquiv c a b hb).injective
  rw [map_nsmul,originalCoverPhysicalDeckPoint_coordinates,map_zero]
  simpa only [two_nsmul] using originalCoverDeckHalfTurn_add_self c

/-- The kernel of the ORIGINAL physical complex-to-complex
covering map has EXACTLY two distinct elements, not merely the
chosen physical deck element included in the kernel. -/
theorem originalCoverPhysicalToBaseHom_kernel_exact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (z : ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :
    originalCoverPhysicalToBaseHom c a b hb z = 0 ↔
      z = 0 ∨ z = originalCoverPhysicalDeckPoint c a b hb := by
  let E := originalCoverPhysicalQuotientEquiv c a b hb
  let B := flatComplexQuotientEquiv a b hb.ne'
  have hiff :
      originalCoverPhysicalToBaseHom c a b hb z = 0 ↔
        originalCoverToBaseTorusHom c (E z) = 0 := by
    change B.symm (originalCoverToBaseTorusHom c (E z))=0 ↔ _
    rw [← map_zero B.symm]
    exact B.symm.injective.eq_iff
  rw [hiff,originalCoverToBaseTorusHom_kernel_exact]
  constructor
  · rintro (h | h)
    · left
      exact E.injective (by simpa using h)
    · right
      exact E.injective
        (h.trans (originalCoverPhysicalDeckPoint_coordinates c a b hb).symm)
  · rintro (rfl | h)
    · left; exact map_zero E
    · right
      rw [h,originalCoverPhysicalDeckPoint_coordinates]

/-- Every original base complex-quotient fibre has exactly TWO
physical covering points. This is the precise degree-two statement
required to construct the genuine associated sign line. -/
theorem originalCoverPhysicalToBaseHom_fibre_exact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (z w : ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb) :
    originalCoverPhysicalToBaseHom c a b hb z =
      originalCoverPhysicalToBaseHom c a b hb w ↔
      z=w ∨ z=w+originalCoverPhysicalDeckPoint c a b hb := by
  have hdiff :
      originalCoverPhysicalToBaseHom c a b hb z =
        originalCoverPhysicalToBaseHom c a b hb w ↔
      originalCoverPhysicalToBaseHom c a b hb (z-w)=0 := by
    rw [map_sub,sub_eq_zero]
  rw [hdiff,originalCoverPhysicalToBaseHom_kernel_exact]
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by simpa only [add_comm] using (sub_eq_iff_eq_add).mp h)
  · rintro (rfl | h)
    · left; exact sub_self _
    · right
      rw [h]
      abel

/-- Any original base point has exactly the two geometrical
cover lifts x and x+deck. This records existence, equality of
images and the fact these two sheets are DISTINCT. -/
theorem originalCoverPhysicalToBaseHom_two_sheets
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : ℂ ⧸ flatComplexPeriodLattice a b hb.ne') :
    ∃ x : ℂ ⧸ originalCoverPhysicalPeriodLattice c a b hb,
      originalCoverPhysicalToBaseHom c a b hb x = y ∧
      (∀ z, originalCoverPhysicalToBaseHom c a b hb z = y ↔
        z=x ∨ z=x+originalCoverPhysicalDeckPoint c a b hb) ∧
      x ≠ x+originalCoverPhysicalDeckPoint c a b hb := by
  obtain ⟨x,hx⟩ :=
    originalCoverPhysicalToBaseHom_surjective c a b hb y
  refine ⟨x,hx,?_,?_⟩
  · intro z
    rw [← hx]
    exact originalCoverPhysicalToBaseHom_fibre_exact c a b hb z x
  · intro h
    have hd : originalCoverPhysicalDeckPoint c a b hb = 0 := by
      apply add_left_cancel (a := x)
      simpa only [add_zero] using h.symm
    exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd

end ArithCoh.Jorgenson.ForwardFlatTorus
