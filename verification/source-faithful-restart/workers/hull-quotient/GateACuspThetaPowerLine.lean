import GateAOriginalCuspThetaSection
/-!
# Gate A3: the cusp theta section as a section of the `M`-th power of the degree-one line

`GateAOriginalCuspThetaSection` glued the cusp theta element with the transitions `-T^M`.
On the infinite chain the sign is a coboundary: rescaling the node-`i` coefficient by
`(-1)^i` turns the transitions into `T^M`, the `M`-th power of the transitions `T` of
`degreeOneLine` (the line `L` of degree one on every component). This module
* defines the adjacent units `T^M` and their cocycle `powerCocycle M` on the SAME node cover,
  and proves `powerCocycle M = linearCocycle ^ M` (`powerCocycle_eq_pow`);
* defines `linePower M` (Oka twist of the unit module by `powerCocycle M`) and the isomorphism
  `linePower (M+1) ≅ twist(linePower M, linearCocycle)` (`linePowerSuccIso`), so `linePower M` is
  the iterated twist `L^{⊗M}` of the degree-one line;
* PROVES the all-pair compatibility of the signed coefficients `(-1)^i θ_i` (no premise) and
  assembles them by `modTwistMk` into the global section `globalSignedCuspSection` of
  `linePower M` and the `O`-linear morphism `signedCuspSection : O → L^{⊗M}`.

On every node the coefficient is `±` the literal cusp equation `(x^M-1)(y^M-1)` times a unit
(`GateAOriginalCuspThetaLimit.nodeSectionFull_cuspThetaElement`).

SCOPE: this is a section of `L^{⊗M}` on the actual formal root chain whose local equations are
the literal cusp equations. It does NOT by itself identify `degreeOneLine` with EtTh's `L_N`,
the chain/cusps with EtTh's `Y_N` and its cusps, or this section with EtTh's `s1`; it does not
construct `R_N`, the two actions, or `JointNativeAt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateACuspThetaPowerLine
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine GateAOriginalDegreeOneLine GateACuspThetaSectionCompat
  GateAOriginalCuspThetaSection
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

variable {D w htwo hw} in
/-- The adjacent value of the generic cocycle construction. -/
theorem genTransition_succ (a : AdjUnits D w htwo hw) (i : ℤ) :
    genTransition a i (i + 1) = (a i (i + 1) (by omega) : _) := by
  have h1 : i ≠ i + 1 := by omega
  have h2 : i < i + 1 := by omega
  rw [genTransition, if_neg h1, if_pos h2, genPositive, dif_pos (by omega)]

variable {D w htwo hw} in
/-- The generic cocycle of the trivial units is the trivial cocycle. -/
theorem genCocycle_one :
    genCocycle (fun (_ _ : ℤ) _ => (1 : (Sections D w htwo hw _)ˣ)) = 1 := by
  apply LocallyRingedSpace.ModCocycle.ext
  intro i j
  change genTransition _ i j = 1
  unfold genTransition genPositive
  split_ifs <;> simp

/-- The adjacent units `T^M`. -/
def powerUnits (M : ℕ) : AdjUnits D w htwo hw := fun i j h => linearUnits D w htwo hw i j h ^ M

/-- The cocycle of `T^M` on the actual node cover. -/
def powerCocycle (M : ℕ) : LocallyRingedSpace.ModCocycle (nodeOpen D w htwo hw) :=
  genCocycle (powerUnits D w htwo hw M)

/-- **`powerCocycle M` is the `M`-th power of the degree-one cocycle.** -/
theorem powerCocycle_eq_pow (M : ℕ) :
    powerCocycle D w htwo hw M = linearCocycle D w htwo hw ^ M := by
  induction M with
  | zero =>
    have h0 : powerUnits D w htwo hw 0 = fun _ _ _ => 1 := by
      funext i j h
      simp [powerUnits]
    rw [pow_zero, powerCocycle, h0]
    exact genCocycle_one
  | succ M ih =>
    rw [pow_succ, ← ih, powerCocycle, powerCocycle, linearCocycle, ← genCocycle_mul]
    congr 1
    funext i j h
    simp [powerUnits, pow_succ]

/-- The `M`-th power `L^{⊗M}` of the degree-one line, in cocycle form on the SAME cover. -/
def linePower (M : ℕ) : SheafOfModules.{u} (Y D w htwo hw).ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (powerCocycle D w htwo hw M)

/-- `L^{⊗(M+1)} ≅ L^{⊗M}` twisted by the degree-one cocycle. -/
def linePowerSuccIso (M : ℕ) :
    linePower D w htwo hw (M + 1) ≅
      LocallyRingedSpace.modTwist (linePower D w htwo hw M) (linearCocycle D w htwo hw) :=
  (LocallyRingedSpace.modTwistFunctorCongr
      (show powerCocycle D w htwo hw (M + 1) =
          powerCocycle D w htwo hw M * linearCocycle D w htwo hw by
        rw [powerCocycle_eq_pow, powerCocycle_eq_pow, pow_succ])).app
      (SheafOfModules.unit (Y D w htwo hw).ringSheaf) ≪≫
    ((LocallyRingedSpace.modTwistFunctorCompIso (powerCocycle D w htwo hw M)
      (linearCocycle D w htwo hw)).app
        (SheafOfModules.unit (Y D w htwo hw).ringSheaf)).symm

/-- The integer sign `(-1)^i`. -/
def sgn (i : ℤ) : ℤ := (((-1 : ℤˣ) ^ i : ℤˣ) : ℤ)

theorem sgn_succ (i : ℤ) : sgn (i + 1) = -sgn i := by
  simp [sgn, zpow_add_one]

variable {M : ℕ}

/-- The signed cusp theta coefficient `(-1)^i θ_i` on node `i`. -/
def signedCoefficient (hM : 0 < M) (i : ℤ) : Sections D w htwo hw (nodeOpen D w htwo hw i) :=
  (sgn i : Sections D w htwo hw (nodeOpen D w htwo hw i)) *
    GateAOriginalCuspThetaSection.nodeCoefficient D w htwo hw hM i

theorem powerTransition_succ (i : ℤ) :
    genTransition (powerUnits D w htwo hw M) i (i + 1) =
      linearIntersection D w htwo hw (i := (⟨i⟩ : ULift.{u} ℤ))
        (j := (⟨i+1⟩ : ULift.{u} ℤ)) (by change i + 1 - i = 1; omega) ^ M := by
  rw [genTransition_succ, powerUnits, Units.val_pow_eq_pow_val, linearUnits, IsUnit.unit_spec]

/-- **Adjacent compatibility of the signed coefficients with the `T^M` transitions.** -/
theorem signed_adjacent (hM : 0 < M) (i j : ℤ) (hf : j - i = 1) :
    restrict D w htwo hw inf_le_left (signedCoefficient D w htwo hw hM i) =
      genTransition (powerUnits D w htwo hw M) i j *
        restrict D w htwo hw inf_le_right (signedCoefficient D w htwo hw hM j) := by
  obtain rfl : j = i + 1 := by omega
  have hc := adjacent_compatibility D w htwo hw hM i (i + 1) (by omega)
  rw [GateAOriginalCuspThetaSection.genTransition_adjacent, cuspIntersection_eq] at hc
  rw [powerTransition_succ, signedCoefficient, signedCoefficient, map_mul, map_mul, map_intCast,
    map_intCast, hc, sgn_succ]
  push_cast
  ring

/-- All-pair compatibility (self, reverse, nonadjacent-empty). -/
theorem signed_compatibility (hM : 0 < M) (i j : ℤ) :
    restrict D w htwo hw inf_le_left (signedCoefficient D w htwo hw hM i) =
      genTransition (powerUnits D w htwo hw M) i j *
        restrict D w htwo hw inf_le_right (signedCoefficient D w htwo hw hM j) := by
  by_cases hij : i = j
  · subst j
    rw [genTransition, if_pos rfl, one_mul]
  by_cases hf : j - i = 1
  · exact signed_adjacent D w htwo hw hM i j hf
  by_cases hb : i - j = 1
  · have hji := signed_adjacent D w htwo hw hM j i hb
    have hp := congrArg (restrict D w htwo hw
      (show nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j ≤
        nodeOpen D w htwo hw j ⊓ nodeOpen D w htwo hw i by order)) hji
    simp only [map_mul, restrict_restrict] at hp
    have ht := genTransition_reverse (powerUnits D w htwo hw M) i j
      (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j) le_rfl
    rw [GateAOriginalDivisorSection.restrict_self] at ht
    calc
      _ = 1 * restrict D w htwo hw inf_le_left
          (signedCoefficient D w htwo hw hM i) := (one_mul _).symm
      _ = _ := by rw [← ht, mul_assoc, ← hp]
  · have hempty := GateANonadjacentNodes.nodeOpen_far D w htwo hw i j hij hf
      (show j - i ≠ -1 by omega)
    have hs : Subsingleton (Sections D w htwo hw
        (nodeOpen D w htwo hw i ⊓ nodeOpen D w htwo hw j)) :=
      CommRingCat.subsingleton_of_isTerminal
        ((Y D w htwo hw).sheaf.isTerminalOfEqEmpty hempty)
    exact hs.elim _ _

/-- Restriction of the signed coefficient to `W ⊓ U_i`. -/
def localSigned (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i : ℤ) :
    Sections D w htwo hw (W ⊓ nodeOpen D w htwo hw i) :=
  restrict D w htwo hw inf_le_right (signedCoefficient D w htwo hw hM i)

theorem localSigned_res (hM : 0 < M) (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) (i : ℤ) :
    restrict D w htwo hw (inf_le_inf h le_rfl) (localSigned D w htwo hw hM W i) =
      localSigned D w htwo hw hM W' i :=
  restrict_restrict D w htwo hw _ _ _

theorem localSigned_compatible (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i j : ℤ) :
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw i by order)
      (localSigned D w htwo hw hM W i) =
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order) ((powerCocycle D w htwo hw M).g i j) *
    restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ W ⊓ nodeOpen D w htwo hw j by order)
      (localSigned D w htwo hw hM W j) := by
  have h := congrArg
    (restrict D w htwo hw (show W ⊓ (nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j) ≤ nodeOpen D w htwo hw i ⊓
      nodeOpen D w htwo hw j by order))
    (signed_compatibility D w htwo hw hM i j)
  simp only [map_mul, restrict_restrict] at h
  simp only [localSigned, restrict_restrict]
  exact h

/-- The signed cusp theta section on `W`, in the actual glued `L^{⊗M}`. -/
def signedCuspSectionOn (hM : 0 < M) (W : Opens (Y D w htwo hw)) :
    (linePower D w htwo hw M).val.obj (op W) :=
  LocallyRingedSpace.modTwistMk
    (N := SheafOfModules.unit (Y D w htwo hw).ringSheaf)
    (c := powerCocycle D w htwo hw M)
    (localSigned D w htwo hw hM W)
    (fun i j => localSigned_compatible D w htwo hw hM W i j)

/-- The global signed cusp theta section of `L^{⊗M}`; constructed, not assumed. -/
def globalSignedCuspSection (hM : 0 < M) :
    (linePower D w htwo hw M).val.obj (op (⊤ : Opens (Y D w htwo hw))) :=
  signedCuspSectionOn D w htwo hw hM ⊤

/-- Its node components are the literal signed cusp theta coefficients. -/
theorem signedCuspSectionOn_component (hM : 0 < M) (W : Opens (Y D w htwo hw)) (i : ℤ) :
    LocallyRingedSpace.modTwistComp (signedCuspSectionOn D w htwo hw hM W) i =
      localSigned D w htwo hw hM W i := rfl

theorem signedCuspSectionOn_naturality (hM : 0 < M) (W W' : Opens (Y D w htwo hw))
    (h : W' ≤ W) :
    LocallyRingedSpace.modRes (signedCuspSectionOn D w htwo hw hM W) W' h =
      signedCuspSectionOn D w htwo hw hM W' := by
  apply LocallyRingedSpace.modTwist_ext
  intro i
  exact localSigned_res D w htwo hw hM W W' h i

/-- The compatible family of sections in the actual sheaf of modules. -/
def signedCuspSectionFamily (hM : 0 < M) : (linePower D w htwo hw M).sections :=
  PresheafOfModules.sectionsMk
    (fun W => signedCuspSectionOn D w htwo hw hM W.unop)
    (fun {W W'} h => signedCuspSectionOn_naturality D w htwo hw hM
      W.unop W'.unop (leOfHom h.unop))

/-- The `O`-linear morphism `O → L^{⊗M}` given by the signed cusp theta section. -/
def signedCuspSection (hM : 0 < M) :
    SheafOfModules.unit (Y D w htwo hw).ringSheaf ⟶ linePower D w htwo hw M :=
  (linePower D w htwo hw M).unitHomEquiv.symm (signedCuspSectionFamily D w htwo hw hM)

theorem signedCuspSection_unitHomEquiv (hM : 0 < M) :
    (linePower D w htwo hw M).unitHomEquiv (signedCuspSection D w htwo hw hM) =
      signedCuspSectionFamily D w htwo hw hM :=
  Equiv.apply_symm_apply _ _

end Iut.SourceFaithful.GateACuspThetaPowerLine
#print axioms Iut.SourceFaithful.GateACuspThetaPowerLine.powerCocycle_eq_pow
#print axioms Iut.SourceFaithful.GateACuspThetaPowerLine.linePowerSuccIso
#print axioms Iut.SourceFaithful.GateACuspThetaPowerLine.signed_compatibility
#print axioms Iut.SourceFaithful.GateACuspThetaPowerLine.globalSignedCuspSection
#print axioms Iut.SourceFaithful.GateACuspThetaPowerLine.signedCuspSection_unitHomEquiv
