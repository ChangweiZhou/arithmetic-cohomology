import GateACuspThetaSectionCompat
import GateAOriginalDegreeOneLine
/-!
# Gate A3: the cusp theta section as a global section of an actual glued line

On the SAME actual inversion-glued formal root chain and the SAME node cover used for
`quadraticLine` and `degreeOneLine`, this module
* forms the adjacent units `-T^M` (literal original overlap sections, transported to the
  actual node intersections) and their cocycle `cuspCocycle` by the existing `genCocycle`;
* proves the unit identity `cuspUnits = -(linearUnits)^M`, i.e. the cusp transitions are
  `(-1) ·` the `M`-th power of the degree-one transitions `T` of `degreeOneLine`;
* glues `cuspLine` (Oka twist of the unit module by `cuspCocycle`);
* PROVES the all-pair compatibility of the node sections of the single completed cusp theta
  element `cuspThetaElement` (no premise), and assembles them by `modTwistMk` into the global
  section `globalCuspThetaSection` and the `O`-linear morphism `cuspThetaSection`.

The coefficients on node `i` are literally `nodeSectionFull i (cuspThetaElement)`, i.e.
`(x^M - 1)(y^M - 1)·∏_{k≥1}(1 - r^{kM}x^M)(1 - r^{kM}y^M)` in the actual completed node ring;
the product factor is a unit, so on every node the zero locus is that of `(x^M-1)(y^M-1)`.

SCOPE: this constructs a cusp-type section of an actual glued line. It does NOT identify
`cuspLine` with EtTh's `L_N^{⊗N}` or this section with EtTh's `s1` (that requires the cusp
normalization and the comparison with the original tempered/log curve), and it does not
construct `R_N`, the two actions, or `JointNativeAt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOriginalCuspThetaSection
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine GateAOriginalDegreeOneLine GateACuspThetaSectionCompat
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The cusp transition `-T^M` transported to the actual node intersection. -/
def cuspIntersection (M : ℕ) {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :=
  ((sourceSpace D w htwo hw).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom
      (cuspTransition D w htwo hw M i)

theorem cuspIntersection_isUnit (M : ℕ) {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    IsUnit (cuspIntersection D w htwo hw M hij) :=
  (cuspTransition_isUnit D w htwo hw M i).map
    ((sourceSpace D w htwo hw).presheaf.map
      (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom

/-- The cusp transition is `-(T)^M` in terms of the degree-one transition. -/
theorem cuspIntersection_eq (M : ℕ) {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    cuspIntersection D w htwo hw M hij = -(linearIntersection D w htwo hw hij) ^ M := by
  have hT : (-LaurentPolynomial.T (M : ℤ) : LaurentPolynomial (Integers D w)) =
      -(LaurentPolynomial.T 1) ^ M := by
    rw [LaurentPolynomial.T_pow, mul_one]
  rw [cuspIntersection, cuspTransition, hT, map_neg, map_pow, map_neg, map_pow]
  rfl

/-- Adjacent cusp units. -/
def cuspUnits (M : ℕ) : AdjUnits D w htwo hw := fun i j h =>
  (cuspIntersection_isUnit D w htwo hw M
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit

/-- **The cusp units are `-(T)^M`**, `T` the transitions of `degreeOneLine`. -/
theorem cuspUnits_eq (M : ℕ) (i j : ℤ) (h : j - i = 1) :
    cuspUnits D w htwo hw M i j h = -(linearUnits D w htwo hw i j h) ^ M := by
  apply Units.ext
  simp only [cuspUnits, linearUnits, IsUnit.unit_spec, Units.val_neg, Units.val_pow_eq_pow_val]
  exact cuspIntersection_eq D w htwo hw M _

/-- The cusp cocycle on the actual node cover. -/
def cuspCocycle (M : ℕ) : LocallyRingedSpace.ModCocycle (nodeOpen D w htwo hw) :=
  genCocycle (cuspUnits D w htwo hw M)

/-- The actual glued cusp line. -/
def cuspLine (M : ℕ) : SheafOfModules.{u} (Y D w htwo hw).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (cuspCocycle D w htwo hw M)

variable {M : ℕ}

/-- Literal cusp theta coefficient on node `i`. -/
def nodeCoefficient (hM : 0 < M) (i : ℤ) : Sections D w htwo hw (nodeOpen D w htwo hw i) :=
  nodeSectionFull D w htwo hw ⟨i⟩ (cuspThetaElement D w htwo hw hM)

theorem genTransition_adjacent (i : ℤ) :
    genTransition (cuspUnits D w htwo hw M) i (i + 1) =
      cuspIntersection D w htwo hw M (i := (⟨i⟩ : ULift.{u} ℤ))
        (j := (⟨i+1⟩ : ULift.{u} ℤ)) (by change i + 1 - i = 1; omega) := by
  have h1 : i ≠ i + 1 := by omega
  have h2 : i < i + 1 := by omega
  rw [genTransition, if_neg h1, if_pos h2, genPositive, dif_pos (by omega)]
  exact IsUnit.unit_spec _

/-- **Adjacent compatibility** of the cusp theta coefficients (proved, no premise). -/
theorem adjacent_compatibility (hM : 0 < M) (i j : ℤ) (hf : j - i = 1) :
    restrict D w htwo hw inf_le_left (nodeCoefficient D w htwo hw hM i) =
      genTransition (cuspUnits D w htwo hw M) i j *
        restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw hM j) := by
  obtain rfl : j = i + 1 := by omega
  rw [genTransition_adjacent]
  exact cuspTheta_intersection_compat D w htwo hw hM
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨i+1⟩ : ULift.{u} ℤ)) (by change i + 1 - i = 1; omega)

/-- All-pair compatibility (self, reverse, nonadjacent-empty). -/
theorem node_compatibility (hM : 0 < M) (i j : ℤ) :
    restrict D w htwo hw inf_le_left (nodeCoefficient D w htwo hw hM i) =
      genTransition (cuspUnits D w htwo hw M) i j *
        restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw hM j) := by
  by_cases hij : i = j
  · subst j
    rw [genTransition, if_pos rfl, one_mul]
  by_cases hf : j - i = 1
  · exact adjacent_compatibility D w htwo hw hM i j hf
  by_cases hb : i - j = 1
  · have hji := adjacent_compatibility D w htwo hw hM j i hb
    have hp := congrArg (restrict D w htwo hw
      (show nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ≤
        nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i by order)) hji
    simp only [map_mul, restrict_restrict] at hp
    have ht := genTransition_reverse (cuspUnits D w htwo hw M) i j
      (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) le_rfl
    rw [GateAOriginalDivisorSection.restrict_self] at ht
    calc
      _ = 1 * restrict D w htwo hw inf_le_left
          (nodeCoefficient D w htwo hw hM i) := (one_mul _).symm
      _ = _ := by rw [← ht, mul_assoc, ← hp]
  · have hempty := GateANonadjacentNodes.nodeOpen_far D w htwo hw i j hij hf
      (show j - i ≠ -1 by omega)
    have hs : Subsingleton (Sections D w htwo hw
        (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j)) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Y D w htwo hw).sheaf.isTerminalOfEqEmpty hempty)
    exact hs.elim _ _

/-- Restriction of the coefficient to `W ⊓ U_i`. -/
def localCoefficient (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i : ℤ) :
    Sections D w htwo hw (W ⊓ nodeOpen D w htwo hw i) :=
  restrict D w htwo hw inf_le_right (nodeCoefficient D w htwo hw hM i)

theorem localCoefficient_res (hM : 0 < M) (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) (i : ℤ) :
    restrict D w htwo hw (inf_le_inf h le_rfl) (localCoefficient D w htwo hw hM W i) =
      localCoefficient D w htwo hw hM W' i :=
  restrict_restrict D w htwo hw _ _ _

theorem localCoefficient_compatible (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i j : ℤ) :
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw i by order)
      (localCoefficient D w htwo hw hM W i) =
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order) ((cuspCocycle D w htwo hw M).g i j) *
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw j by order)
      (localCoefficient D w htwo hw hM W j) := by
  have h := congrArg
    (restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order))
    (node_compatibility D w htwo hw hM i j)
  simp only [map_mul, restrict_restrict] at h
  simp only [localCoefficient, restrict_restrict]
  exact h

/-- The cusp theta section on `W`, assembled in the actual glued cusp line. -/
def cuspThetaSectionOn (hM : 0 < M) (W : Opens (Y D w htwo hw)) :
    (cuspLine D w htwo hw M).val.obj (op W) :=
  LocallyRingedSpace.modTwistMk
    (N := SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (c := cuspCocycle D w htwo hw M)
    (localCoefficient D w htwo hw hM W)
    (fun i j => localCoefficient_compatible D w htwo hw hM W i j)

/-- The global cusp theta section; constructed, not assumed. -/
def globalCuspThetaSection (hM : 0 < M) :
    (cuspLine D w htwo hw M).val.obj (op (⊤ : Opens (Y D w htwo hw))) :=
  cuspThetaSectionOn D w htwo hw hM ⊤

/-- Its node components are the literal cusp theta coefficients. -/
theorem cuspThetaSectionOn_component (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i : ℤ) :
    LocallyRingedSpace.modTwistComp (cuspThetaSectionOn D w htwo hw hM W) i =
      localCoefficient D w htwo hw hM W i := rfl

theorem cuspThetaSectionOn_naturality (hM : 0 < M) (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) :
    LocallyRingedSpace.modRes (cuspThetaSectionOn D w htwo hw hM W) W' h =
      cuspThetaSectionOn D w htwo hw hM W' := by
  apply LocallyRingedSpace.modTwist_ext
  intro i
  exact localCoefficient_res D w htwo hw hM W W' h i

/-- The compatible family of sections in the actual sheaf of modules. -/
def cuspThetaSectionFamily (hM : 0 < M) : (cuspLine D w htwo hw M).sections :=
  PresheafOfModules.sectionsMk
    (fun W => cuspThetaSectionOn D w htwo hw hM W.unop)
    (fun {W W'} h => cuspThetaSectionOn_naturality D w htwo hw hM
      W.unop W'.unop (leOfHom h.unop))

/-- The `O`-linear morphism `O → cuspLine` given by the cusp theta section. -/
def cuspThetaSection (hM : 0 < M) :
    SheafOfModules.unit (Y D w htwo hw).ringSheaf ⟶ cuspLine D w htwo hw M :=
  (cuspLine D w htwo hw M).unitHomEquiv.symm (cuspThetaSectionFamily D w htwo hw hM)

theorem cuspThetaSection_unitHomEquiv (hM : 0 < M) :
    (cuspLine D w htwo hw M).unitHomEquiv (cuspThetaSection D w htwo hw hM) =
      cuspThetaSectionFamily D w htwo hw hM :=
  Equiv.apply_symm_apply _ _

end Iut.SourceFaithful.GateAOriginalCuspThetaSection
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaSection.cuspUnits_eq
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaSection.node_compatibility
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaSection.globalCuspThetaSection
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaSection.cuspThetaSection_unitHomEquiv
