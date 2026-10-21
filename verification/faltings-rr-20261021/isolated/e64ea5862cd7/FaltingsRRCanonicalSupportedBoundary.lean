import Lean.Util.CollectAxioms
import FaltingsRRCanonicalDualInsertionRow
import FaltingsRRSupportedProductBoundary

/- Private actual Cartier supported-product boundary application.
SOURCE ONLY / UNCOMPILED. Uses the original inverse-ideal row, original O_D
product, and original free Cech maps. It supplies the literal q,b,c input to
arithmeticCechConnectingRepresentative; no trace/pairing equality is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField Finset
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.CechSys
open ArithCoh.Faltings.RRSupportedProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

private abbrev inverseIdealTarget := arithmeticSerreTarget C (immersionIdealSheaf i) hI
private abbrev supportedTarget := restrictQuot i (inverseIdealTarget C i hI)

/-- Restriction preserves the actual O_D product on the original supported
quotient. This is the original pullback module's scalar law. -/
theorem canonicalSupportedProduct_restrict {W W' : C.X.Opens} (h : W' ≤ W)
    (a : Γ(D, i ⁻¹ᵁ W)) (w : Γ(supportedTarget C i hI, W)) :
    ArithCoh.Geom.moduleRes (supportedTarget C i hI) h (canonicalSupportedProduct C i hI W a w) =
      canonicalSupportedProduct C i hI W'
        (D.presheaf.map (homOfLE (show i ⁻¹ᵁ W' ≤ i ⁻¹ᵁ W from fun _ hx => h hx)).op a)
        (ArithCoh.Geom.moduleRes (supportedTarget C i hI) h w) := by
  let L := (Scheme.Modules.pullback i).obj (inverseIdealTarget C i hI)
  change L.val.map (homOfLE (show i ⁻¹ᵁ W' ≤ i ⁻¹ᵁ W from fun _ hx => h hx)).op
      (a • (show Γ(L, i ⁻¹ᵁ W) from w)) = _
  exact L.val.map_smul _ a w

variable {J : Type} [LinearOrder J] [Fintype J]
  (O : OpenSys C.X.toTopCat J)
  (a : Γ(D, i ⁻¹ᵁ O.O ∅))
  (w : Γ(supportedTarget C i hI, O.O ∅))
  (b : ∀ I : Idx J 1, Γ(C.X, O.O I.1))
  (v : ∀ I : Idx J 1, Γ(inverseIdealTarget C i hI, O.O I.1))
  (hb : ∀ j : J, i.app (O.O {j}) (b ⟨{j}, by simp⟩) =
    D.presheaf.map (homOfLE
      (show i ⁻¹ᵁ O.O {j} ≤ i ⁻¹ᵁ O.O ∅ from fun _ hx => O.anti (empty_subset {j}) hx)).op a)
  (hv : ∀ j : J,
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (inverseIdealTarget C i hI)).app (O.O {j}) (v ⟨{j}, by simp⟩) =
      ArithCoh.Geom.moduleRes (supportedTarget C i hI) (O.anti (empty_subset {j})) w)

include hb hv in
/-- Actual scalar and line lifts give the original product lift, not an
independently postulated lift of a functional. -/
private theorem canonicalLocalProducts_over (j : J) :
    (canonicalDualInsertionRow C i hI hO).g.app (O.O {j})
      (b ⟨{j}, by simp⟩ • v ⟨{j}, by simp⟩) =
    sres (modAb (supportedTarget C i hI)) (O.anti (empty_subset {j}))
      (canonicalSupportedProduct C i hI (O.O ∅) a w) := by
  exact (canonicalSupportedProduct_lift C i hI (O.O {j}) _ _
    (b ⟨{j}, by simp⟩) (v ⟨{j}, by simp⟩) (hb j) (hv j)).trans
      (canonicalSupportedProduct_restrict C i hI (O.anti (empty_subset {j})) a w).symm

private theorem canonicalDualInsertionAbRow_shortExact :
    (abelianRow (canonicalDualInsertionRow C i hI hO)).ShortExact :=
  (canonicalDualInsertionRow_shortExact C i hI hO).map_of_exact
    (ArithCoh.TwistGeneration.moduleSheafToAb C.X)

/-- Literal K^0 -> supported quotient map for a*w. -/
def canonicalProduct_q : ArithCoh.CechRes.K O 0 ⟶ modAb (supportedTarget C i hI) :=
  sectionMap O (supportedTarget C i hI) (canonicalSupportedProduct C i hI (O.O ∅) a w)

/-- Literal K^1 -> omega(I^-1) map, given by b_j*v_j. -/
def canonicalProduct_b : ArithCoh.CechRes.K O 1 ⟶ modAb (inverseIdealTarget C i hI) :=
  productLift O (inverseIdealTarget C i hI) b v

/-- Literal K^2 -> S6-target(O) kernel map of the product differential. -/
def canonicalProduct_c : ArithCoh.CechRes.K O 2 ⟶ modAb (canonicalDualInsertionRow C i hI hO).X₁ :=
  productBoundary O (canonicalDualInsertionRow C i hI hO) b v
    (canonicalSupportedProduct C i hI (O.O ∅) a w)
    (canonicalLocalProducts_over C i hI hO O a w b v hb hv)
    (canonicalDualInsertionAbRow_shortExact C i hI hO)

include hb hv in
theorem canonicalProduct_b_over :
    canonicalProduct_b C i hI O b v ≫ (abelianRow (canonicalDualInsertionRow C i hI hO)).g =
      dK O 0 ≫ canonicalProduct_q C i hI O a w :=
  productLift_over O (canonicalDualInsertionRow C i hI hO) b v
    (canonicalSupportedProduct C i hI (O.O ∅) a w)
    (canonicalLocalProducts_over C i hI hO O a w b v hb hv)

theorem canonicalProduct_c_inclusion :
    canonicalProduct_c C i hI hO O a w b v hb hv ≫
      (abelianRow (canonicalDualInsertionRow C i hI hO)).f =
        dK O 1 ≫ canonicalProduct_b C i hI O b v :=
  productBoundary_inclusion O (canonicalDualInsertionRow C i hI hO) b v
    (canonicalSupportedProduct C i hI (O.O ∅) a w)
    (canonicalLocalProducts_over C i hI hO O a w b v hb hv)
    (canonicalDualInsertionAbRow_shortExact C i hI hO)

theorem canonicalProduct_c_closed :
    dK O 2 ≫ canonicalProduct_c C i hI hO O a w b v hb hv = 0 :=
  productBoundary_closed O (canonicalDualInsertionRow C i hI hO) b v
    (canonicalSupportedProduct C i hI (O.O ∅) a w)
    (canonicalLocalProducts_over C i hI hO O a w b v hb hv)
    (canonicalDualInsertionAbRow_shortExact C i hI hO)

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.canonicalSupportedProduct_restrict,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_b_over,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_c_inclusion,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_c_closed] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
