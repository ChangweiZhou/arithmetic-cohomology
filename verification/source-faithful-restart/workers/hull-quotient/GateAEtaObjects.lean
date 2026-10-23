import GateAEtaTorsor
import LocalTemperedPathSection

/-!
# `E` from a tower of theta-root OBJECTS of the original tempered category (Gate A, premise `E`)

`GateAEtaTorsor` derives `E` from abstract fibre data. Here the fibres are the ACTUAL fibres of
objects of the ORIGINAL tempered cover category `TempObj (O_K, R, A)` of the original presentation,
with `H ≤ Π_Y ≤ Π_X` acting through `Π_X = Aut(fibre functor)`:

* `objAct X : H →* Perm (F X)`: the action of `H` on the generic fibre of ANY object `X`;
  `objAct_isOpen_stabilizer`: stabilizers are open (topology of `Π_X`);
* `ThetaRootObjects`: objects `Z N` (`N : ℕ+`) with level MORPHISMS `Z (N k) ⟶ Z N` of the original
  category, the multiplication of the actual `μ_N` on their fibres (free, semilinear for
  `arithmetic A`), marked fibre points with `H`-stable `μ_N`-orbits, and compatibility of the level
  maps with `μ` and the marks. Equivariance of the level maps is NOT a field: it is the naturality
  of `Π_X` (`FibreAut.app_naturality`);
* `ThetaRootObjects.etaSystem`: the resulting `CompatibleCoverEtaSystem A C H`.

What remains for `E` is exactly an inhabitant of `ThetaRootObjects` for the theta-root covers
`Ÿ_N` of EtTh Prop. 1.1 over the doubled cover `Ÿ`, with `H = doubledH`.

CAUTION: `ThetaRootObjects` does NOT pin the class. A split tower (`N` copies of `Ÿ`, with `μ_N`
permuting the copies) satisfies every field and yields the trivial system. The source `E` is the
system for the ACTUAL theta-root objects, whose fibre points are the `N`-th roots of `Θ̈`. This
module only turns such objects into `E`; it does not construct them.
-/

noncomputable section

open CategoryTheory Pi1.Orbifold

namespace Iut.SourceFaithful.GateAEtaObjects

open NumberField Iut.Anabelian TemperedFundamentalGroups
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
open LocalTemperedNativePoint LocalTemperedPathSection GateAEtaTorsor

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
  (H : Subgroup (PiY h27 D w C))

/-- Objects of the ORIGINAL tempered cover category. -/
abbrev TObj := TempObj (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)

/-- The generic fibre of an object (the fibre functor defining `Π_X`). -/
abbrev Fib (X : TObj h27 D w) := (genericTemperedFibre h27 D w).obj X

/-- **The action of `H ≤ Π_Y ≤ Π_X` on the generic fibre of an object.** -/
def objAct (X : TObj h27 D w) : H →* Equiv.Perm (Fib h27 D w X) where
  toFun g :=
    { toFun := fun x => FibreAut.app (g.1.1 : FibreAut (genericTemperedFibre h27 D w)) X x
      invFun := fun x => FibreAut.app (g.1.1 : FibreAut (genericTemperedFibre h27 D w))⁻¹ X x
      left_inv := fun x => FibreAut.inv_app_app _ X x
      right_inv := fun x => FibreAut.app_inv_app _ X x }
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

theorem objAct_apply (X : TObj h27 D w) (g : H) (x : Fib h27 D w X) :
    objAct h27 D w C H X g x =
      FibreAut.app (g.1.1 : FibreAut (genericTemperedFibre h27 D w)) X x := rfl

theorem objAct_isOpen_stabilizer (X : TObj h27 D w) (x : Fib h27 D w X) :
    IsOpen {g : H | objAct h27 D w C H X g x = x} :=
  (FibreAut.isOpen_stabilizer_singleton (genericTemperedFibre h27 D w) X x).preimage
    (continuous_subtype_val.comp continuous_subtype_val)

/-- **A tower of theta-root objects** of the original tempered category over the marked point. -/
structure ThetaRootObjects where
  Z : ℕ+ → TObj h27 D w
  lvl : ∀ N k : ℕ+, Z (N * k) ⟶ Z N
  smul : ∀ N : ℕ+, Mu h27 D w N → Fib h27 D w (Z N) → Fib h27 D w (Z N)
  smul_one : ∀ (N : ℕ+) (y : Fib h27 D w (Z N)), smul N 1 y = y
  smul_mul : ∀ (N : ℕ+) (a b : Mu h27 D w N) (y : Fib h27 D w (Z N)),
    smul N (a * b) y = smul N a (smul N b y)
  free : ∀ (N : ℕ+) (a : Mu h27 D w N) (y : Fib h27 D w (Z N)), smul N a y = y → a = 1
  semilinear : ∀ (N : ℕ+) (g : H) (a : Mu h27 D w N) (y : Fib h27 D w (Z N)),
    objAct h27 D w C H (Z N) g (smul N a y) =
      smul N (galoisMu h27 D w N (arithmetic h27 D w A g.1.1) a) (objAct h27 D w C H (Z N) g y)
  t : ∀ N : ℕ+, Fib h27 D w (Z N)
  orbit : ∀ (N : ℕ+) (g : H), ∃ a : Mu h27 D w N, objAct h27 D w C H (Z N) g (t N) = smul N a (t N)
  lvl_smul : ∀ (N k : ℕ+) (a : Mu h27 D w (N * k)) (y : Fib h27 D w (Z (N * k))),
    (genericTemperedFibre h27 D w).map (lvl N k) (smul (N * k) a y) =
      smul N (muPower h27 D w N k a) ((genericTemperedFibre h27 D w).map (lvl N k) y)
  lvl_t : ∀ N k : ℕ+, (genericTemperedFibre h27 D w).map (lvl N k) (t (N * k)) = t N

namespace ThetaRootObjects

variable {h27 D w A C H} (T : ThetaRootObjects h27 D w A C H)

/-- The fibre tower; equivariance of the level maps is naturality of `Π_X`. -/
def toTower : KummerFibreTower h27 D w A C H where
  F N := Fib h27 D w (T.Z N)
  act N := objAct h27 D w C H (T.Z N)
  smul := T.smul
  smul_one := T.smul_one
  smul_mul := T.smul_mul
  free := T.free
  semilinear := T.semilinear
  t := T.t
  orbit := T.orbit
  isOpen_stabilizer N := objAct_isOpen_stabilizer h27 D w C H (T.Z N) (T.t N)
  lvl N k := (genericTemperedFibre h27 D w).map (T.lvl N k)
  lvl_act N k _ y := (FibreAut.app_naturality _ (T.lvl N k) y).symm
  lvl_smul := T.lvl_smul
  lvl_t := T.lvl_t

/-- **`E` from a tower of theta-root objects of the original tempered category.** -/
def etaSystem : CompatibleCoverEtaSystem h27 D w A C H := T.toTower.etaSystem

end ThetaRootObjects

end Iut.SourceFaithful.GateAEtaObjects

#print axioms Iut.SourceFaithful.GateAEtaObjects.ThetaRootObjects.etaSystem
