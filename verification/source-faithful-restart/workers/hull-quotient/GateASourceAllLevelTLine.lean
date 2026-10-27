import GateASourceEtaLevelLine

/-! SOURCE ONLY. Literal T-line construction on every original coherent
local model, extending the existing fixed-D,w construction. This module
constructs an actual sheaf and its tensor square, but DOES NOT prove
component degree, Pic classification, prescribed EtTh L_n identification,
power marking or either source lift. No remote global tensor-gluing work
is duplicated. Noetherianity is only for the original O_Kn models. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateASourceAllLevelTLine
open GateASourceEtaLevelLine
variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (r : R) (hr : r ∈ I)

/-! ### Cocycles from adjacent units on the actual chain -/

/-- Adjacent unit data on the actual node intersections. -/
abbrev AdjUnits := ∀ i j : ℤ, j - i = 1 →
  (Sections R I r hr (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j))ˣ

variable {R I r hr}

def genPositive (a : AdjUnits R I r hr) (i j : ℤ) :
    (Sections R I r hr (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j))ˣ :=
  if h : j - i = 1 then a i j h else 1

def genTransition (a : AdjUnits R I r hr) (i j : ℤ) :
    Sections R I r hr (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j) :=
  if i = j then 1 else if i < j then genPositive a i j else
    restrict R I r hr (show
      nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ≤
      nodeOpen R I r hr j ⊓ nodeOpen R I r hr i by order)
      ((genPositive a j i)⁻¹ :
        (Sections R I r hr (nodeOpen R I r hr j ⊓ nodeOpen R I r hr i))ˣ)

theorem genTransition_reverse (a : AdjUnits R I r hr) (i j : ℤ)
    (W : Opens (Y R I r hr)) (h : W ≤ nodeOpen R I r hr i ⊓ nodeOpen R I r hr j) :
    restrict R I r hr h (genTransition a i j) *
      restrict R I r hr (show W ≤ nodeOpen R I r hr j ⊓
        nodeOpen R I r hr i by order) (genTransition a j i) = 1 := by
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
def genCocycle (a : AdjUnits R I r hr) :
    LocallyRingedSpace.ModCocycle (nodeOpen R I r hr) where
  g := genTransition a
  self i := by simp [genTransition]
  mul i j k := by
    change restrict R I r hr _ (genTransition a i j) *
      restrict R I r hr _ (genTransition a j k) =
        restrict R I r hr _ (genTransition a i k)
    by_cases hij : i = j
    · subst j
      simp [genTransition]
    by_cases hjk : j = k
    · subst k
      simp [genTransition]
    by_cases hik : i = k
    · subst k
      simpa [genTransition] using genTransition_reverse a i j
        (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ⊓ nodeOpen R I r hr i)
        (by order)
    · have hempty := triple_empty R I r hr hij hik hjk
      have hs : Subsingleton (Sections R I r hr
          (nodeOpen R I r hr i ⊓ nodeOpen R I r hr j ⊓ nodeOpen R I r hr k)) :=
        CommRingCat.subsingleton_of_isTerminal ((Y R I r hr).sheaf.isTerminalOfEqEmpty hempty)
      exact hs.elim _ _

theorem genTransition_mul (a b : AdjUnits R I r hr) (i j : ℤ) :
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
theorem genCocycle_mul (a b : AdjUnits R I r hr) :
    genCocycle (fun i j h => a i j h * b i j h) = genCocycle a * genCocycle b :=
  LocallyRingedSpace.ModCocycle.ext fun i j => genTransition_mul a b i j

variable (R I r hr)

/-- The original quadratic transitions as adjacent units. -/
def quadraticUnits : AdjUnits R I r hr := fun i j h =>
  (intersectionTransition_isUnit R I r hr
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit

/-- The existing original `divisorCocycle` is the cocycle of the quadratic units. -/
theorem divisorCocycle_eq : divisorCocycle R I r hr = genCocycle (quadraticUnits R I r hr) :=
  LocallyRingedSpace.ModCocycle.ext fun _ _ => rfl

/-! ### The original degree-one transition `T` -/

/-- The genuine `T` (degree one) transition as a section on the actual overlap. -/
def linearTransition (i : ULift.{u} ℤ) :=
  overlapLaurentSection R I r hr i (LaurentPolynomial.T 1)

theorem quadraticTransition_eq_sq (i : ULift.{u} ℤ) :
    quadraticTransition R I r hr i =
      linearTransition R I r hr i * linearTransition R I r hr i := by
  rw [quadraticTransition, linearTransition, ← map_mul, ← LaurentPolynomial.T_add]
  rfl

/-- The same `T` section transported to the actual node intersection. -/
def linearIntersection {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :=
  ((Y R I r hr).presheaf.map
    (eqToHom (congrArg op (overlapOpen_eq R I r hr hij)))).hom
      (linearTransition R I r hr i)

theorem linearIntersection_isUnit {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    IsUnit (linearIntersection R I r hr hij) :=
  ((LaurentPolynomial.isUnit_T 1).map (overlapLaurentSection R I r hr i)).map
    ((Y R I r hr).presheaf.map
      (eqToHom (congrArg op (overlapOpen_eq R I r hr hij)))).hom

/-- The original quadratic intersection transition is the square of `T`. -/
theorem intersectionTransition_eq_sq {i j : ULift.{u} ℤ} (hij : j.down - i.down = 1) :
    intersectionTransition R I r hr hij =
      linearIntersection R I r hr hij * linearIntersection R I r hr hij := by
  rw [intersectionTransition, linearIntersection, ← map_mul, quadraticTransition_eq_sq]

def linearUnits : AdjUnits R I r hr := fun i j h =>
  (linearIntersection_isUnit R I r hr
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h).unit

/-- The cocycle of the degree-one line on the SAME actual node cover. -/
def linearCocycle : LocallyRingedSpace.ModCocycle (nodeOpen R I r hr) :=
  genCocycle (linearUnits R I r hr)

theorem quadraticUnits_eq :
    quadraticUnits R I r hr =
      fun i j h => linearUnits R I r hr i j h * linearUnits R I r hr i j h := by
  funext i j h
  apply Units.ext
  exact intersectionTransition_eq_sq R I r hr
    (i := (⟨i⟩ : ULift.{u} ℤ)) (j := (⟨j⟩ : ULift.{u} ℤ)) h

/-- **Cocycle identity**: the original quadratic-divisor cocycle is the square of the
degree-one cocycle. -/
theorem divisorCocycle_eq_sq :
    divisorCocycle R I r hr = linearCocycle R I r hr * linearCocycle R I r hr := by
  rw [divisorCocycle_eq, quadraticUnits_eq, genCocycle_mul]
  rfl

/-- The degree-one line `L`, glued by Oka from the literal `T` transitions. -/
def literalTLine : SheafOfModules.{u} (Y R I r hr).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y R I r hr).ringSheaf)
    (linearCocycle R I r hr)

/-- `L ⊗ L`, as the twist of `L` by its own cocycle. -/
def literalTLineTensorSquare : SheafOfModules.{u} (Y R I r hr).ringSheaf :=
  LocallyRingedSpace.modTwist (literalTLine R I r hr) (linearCocycle R I r hr)

/-- **`O(D_N) ≅ L ⊗ L`** on the actual chain. -/
def quadraticLineIsoTensorSquare : quadraticLine R I r hr ≅ literalTLineTensorSquare R I r hr :=
  (LocallyRingedSpace.modTwistFunctorCongr (divisorCocycle_eq_sq R I r hr)).app
      (SheafOfModules.unit (Y R I r hr).ringSheaf) ≪≫
    ((LocallyRingedSpace.modTwistFunctorCompIso (linearCocycle R I r hr)
      (linearCocycle R I r hr)).app
        (SheafOfModules.unit (Y R I r hr).ringSheaf)).symm


/-- Actual all-level candidate on the SAME fixed coherent original tower;
not a replacement field, root or prescribed source-line premise. -/
def actualLiteralTLine (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D)
    (hw : Iut.IsBadK D w) (n : ℕ+) :=
  let T := GateASourceConstTower.Actual.actualTower D w htwo hw
  literalTLine (T.R n) (T.I n) (T.q n) (T.q_mem n)

end Iut.SourceFaithful.GateASourceAllLevelTLine
#print axioms Iut.SourceFaithful.GateASourceAllLevelTLine.linearCocycle
#print axioms Iut.SourceFaithful.GateASourceAllLevelTLine.literalTLine
#print axioms Iut.SourceFaithful.GateASourceAllLevelTLine.quadraticLineIsoTensorSquare
#print axioms Iut.SourceFaithful.GateASourceAllLevelTLine.actualLiteralTLine
