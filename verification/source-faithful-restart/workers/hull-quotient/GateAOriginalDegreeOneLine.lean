import GateAOriginalDivisorCoefficient
/-!
# Gate A2: the degree-one line `L` and `O(D_N) ≅ L ⊗ L` on the actual chain

EtTh (pp. 12-17) writes `L_N` for the line bundle on the normalized chain whose degree
on every component is `1`. It notes `L̈_N = L_N|Ÿ_N ≅ L_{2N}^{⊗2}` and
`O_{Ÿ_N}(D_N) ≅ L̈_N`, and calls `τ_N` a section with zero locus `D_N` (the theta
trivialization).

On the SAME actual inversion-glued formal chain used for `quadraticLine = O(D_N)`,
this module:
* builds the line `degreeOneLine` from the original adjacent Laurent transition `T`
  (the transition `T^1`, i.e. degree one across each node), using the same Oka gluing;
* proves at the level of cocycles that the original quadratic transitions are the squares
  `divisorCocycle = linearCocycle * linearCocycle`;
* constructs the isomorphism `quadraticLine ≅ twist(degreeOneLine, linearCocycle)`
  (`L̈ ≅ L ⊗ L` in Oka's cocycle-twist form);
* transports the constructed divisor section to `thetaTrivialization`, a morphism from the
  unit module to `L ⊗ L` (the tau side).

No identification `Pic ≅ ℤ^ℤ` is claimed. `degreeOneLine` is the line glued from the
literal `T` transitions; it is not shown to be the unique line of that degree. This module
does not construct `s1`, `R_N`, or any analytic generic-fibre object.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOriginalDegreeOneLine
open NumberField Iut.LocalConstruct ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine GateAOriginalDivisorSection
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-! ### Cocycles from adjacent units on the actual chain -/

/-- Adjacent unit data on the actual node intersections. -/
abbrev AdjUnits := ∀ i j : ℤ, j - i = 1 →
  (Sections D w htwo hw (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j))ˣ

variable {D w htwo hw}

def genPositive (a : AdjUnits D w htwo hw) (i j : ℤ) :
    (Sections D w htwo hw (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j))ˣ :=
  if h : j - i = 1 then a i j h else 1

def genTransition (a : AdjUnits D w htwo hw) (i j : ℤ) :
    Sections D w htwo hw (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) :=
  if i = j then 1 else if i < j then genPositive a i j else
    restrict D w htwo hw (show
      nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ≤
      nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i by order)
      ((genPositive a j i)⁻¹ :
        (Sections D w htwo hw (nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i))ˣ)

theorem genTransition_reverse (a : AdjUnits D w htwo hw) (i j : ℤ)
    (W : Opens (Y D w htwo hw)) (h : W ≤ nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) :
    restrict D w htwo hw h (genTransition a i j) *
      restrict D w htwo hw (show W ≤ nodeOpen D w htwo hw j ⊓
        nodeOpen D w htwo hw i by order) (genTransition a j i) = 1 := by
  by_cases he : i = j
  · subst j
    simp [genTransition]
  by_cases hij : i < j
  · have hji : ¬ (j < i) := by omega
    simp only [genTransition, if_neg he, if_pos hij, if_neg (Ne.symm he), if_neg hji,
      restrict_restrict]
    rw [← map_mul]
    simp
  · have hji : j < i := by omega
    simp only [genTransition, if_neg he, if_neg hij, if_neg (Ne.symm he), if_pos hji,
      restrict_restrict]
    rw [← map_mul]
    simp

/-- The cocycle on the actual node cover determined by adjacent units. -/
def genCocycle (a : AdjUnits D w htwo hw) :
    LocallyRingedSpace.ModCocycle (nodeOpen D w htwo hw) where
  g := genTransition a
  self i := by simp [genTransition]
  mul i j k := by
    change restrict D w htwo hw _ (genTransition a i j) *
      restrict D w htwo hw _ (genTransition a j k) =
        restrict D w htwo hw _ (genTransition a i k)
    by_cases hij : i = j
    · subst j
      simp [genTransition]
    by_cases hjk : j = k
    · subst k
      simp [genTransition]
    by_cases hik : i = k
    · subst k
      simpa [genTransition] using genTransition_reverse a i j
        (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i)
        (by order)
    · have hempty := triple_empty D w htwo hw hij hik hjk
      have hs : Subsingleton (Sections D w htwo hw
          (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw k)) :=
        CommRingCat.subsingleton_of_isTerminal ((Y D w htwo hw).sheaf.isTerminalOfEqEmpty hempty)
      exact hs.elim _ _

theorem genTransition_mul (a b : AdjUnits D w htwo hw) (i j : ℤ) :
    genTransition (fun i j h => a i j h * b i j h) i j =
      genTransition a i j * genTransition b i j := by
  by_cases he : i = j
  · simp [genTransition, he]
  by_cases hij : i < j
  · simp only [genTransition, if_neg he, if_pos hij, genPositive]
    split_ifs <;> simp
  · simp only [genTransition, if_neg he, if_neg hij, genPositive]
    split_ifs <;> simp [map_mul, mul_comm]

/-- Multiplicativity of the cocycle construction. -/
theorem genCocycle_mul (a b : AdjUnits D w htwo hw) :
    genCocycle (fun i j h => a i j h * b i j h) = genCocycle a * genCocycle b :=
  LocallyRingedSpace.ModCocycle.ext fun i j => genTransition_mul a b i j

variable (D w htwo hw)

/-- The original quadratic transitions as adjacent units. -/
def quadraticUnits : AdjUnits D w htwo hw := fun i j h =>
  (intersectionTransition_isUnit D w htwo hw
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit

/-- The existing original `divisorCocycle` is the cocycle of the quadratic units. -/
theorem divisorCocycle_eq : divisorCocycle D w htwo hw = genCocycle (quadraticUnits D w htwo hw) :=
  LocallyRingedSpace.ModCocycle.ext fun _ _ => rfl

/-! ### The original degree-one transition `T` -/

/-- The genuine `T` (degree one) transition as a section on the actual overlap. -/
def linearTransition (i : ULift.{u} ℤ) :=
  overlapLaurentSection D w htwo hw i (LaurentPolynomial.T 1)

theorem quadraticTransition_eq_sq (i : ULift.{u} ℤ) :
    quadraticTransition D w htwo hw i =
      linearTransition D w htwo hw i * linearTransition D w htwo hw i := by
  rw [quadraticTransition, linearTransition, ← map_mul, ← LaurentPolynomial.T_add]
  rfl

/-- The same `T` section transported to the actual node intersection. -/
def linearIntersection {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :=
  ((sourceSpace D w htwo hw).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom
      (linearTransition D w htwo hw i)

theorem linearIntersection_isUnit {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    IsUnit (linearIntersection D w htwo hw hij) :=
  ((LaurentPolynomial.isUnit_T 1).map (overlapLaurentSection D w htwo hw i)).map
    ((sourceSpace D w htwo hw).presheaf.map
      (eqToHom (congrArg op (overlapOpen_eq D w htwo hw hij)))).hom

/-- The original quadratic intersection transition is the square of `T`. -/
theorem intersectionTransition_eq_sq {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    intersectionTransition D w htwo hw hij =
      linearIntersection D w htwo hw hij * linearIntersection D w htwo hw hij := by
  rw [intersectionTransition, linearIntersection, ← map_mul, quadraticTransition_eq_sq]

def linearUnits : AdjUnits D w htwo hw := fun i j h =>
  (linearIntersection_isUnit D w htwo hw
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit

/-- The cocycle of the degree-one line on the SAME actual node cover. -/
def linearCocycle : LocallyRingedSpace.ModCocycle (nodeOpen D w htwo hw) :=
  genCocycle (linearUnits D w htwo hw)

theorem quadraticUnits_eq :
    quadraticUnits D w htwo hw =
      fun i j h => linearUnits D w htwo hw i j h * linearUnits D w htwo hw i j h := by
  funext i j h
  apply Units.ext
  exact intersectionTransition_eq_sq D w htwo hw
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h

/-- **Cocycle identity**: the original quadratic-divisor cocycle is the square of the
degree-one cocycle. -/
theorem divisorCocycle_eq_sq :
    divisorCocycle D w htwo hw = linearCocycle D w htwo hw * linearCocycle D w htwo hw := by
  rw [divisorCocycle_eq, quadraticUnits_eq, genCocycle_mul]
  rfl

/-- The degree-one line `L`, glued by Oka from the literal `T` transitions. -/
def degreeOneLine : SheafOfModules.{u} (Y D w htwo hw).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (linearCocycle D w htwo hw)

/-- `L ⊗ L`, as the twist of `L` by its own cocycle. -/
def degreeOneLineSq : SheafOfModules.{u} (Y D w htwo hw).ringSheaf :=
  LocallyRingedSpace.modTwist (degreeOneLine D w htwo hw) (linearCocycle D w htwo hw)

/-- **`O(D_N) ≅ L ⊗ L`** on the actual chain. -/
def quadraticLineIsoSq : quadraticLine D w htwo hw ≅ degreeOneLineSq D w htwo hw :=
  (LocallyRingedSpace.modTwistFunctorCongr (divisorCocycle_eq_sq D w htwo hw)).app
      (SheafOfModules.unit (Y D w htwo hw).ringSheaf) ≪≫
    ((LocallyRingedSpace.modTwistFunctorCompIso (linearCocycle D w htwo hw)
      (linearCocycle D w htwo hw)).app
        (SheafOfModules.unit (Y D w htwo hw).ringSheaf)).symm

/-- The theta trivialization: the constructed divisor section, transported to `L ⊗ L`. -/
def thetaTrivialization :
    SheafOfModules.unit (Y D w htwo hw).ringSheaf ⟶ degreeOneLineSq D w htwo hw :=
  divisorSection D w htwo hw ≫ (quadraticLineIsoSq D w htwo hw).hom

/-- Composing with the inverse isomorphism recovers the original divisor section exactly. -/
theorem thetaTrivialization_inv :
    thetaTrivialization D w htwo hw ≫ (quadraticLineIsoSq D w htwo hw).inv =
      divisorSection D w htwo hw := by
  simp [thetaTrivialization]

end Iut.SourceFaithful.GateAOriginalDegreeOneLine
#print axioms Iut.SourceFaithful.GateAOriginalDegreeOneLine.divisorCocycle_eq_sq
#print axioms Iut.SourceFaithful.GateAOriginalDegreeOneLine.quadraticLineIsoSq
#print axioms Iut.SourceFaithful.GateAOriginalDegreeOneLine.thetaTrivialization_inv
