import FaltingsRRCanonicalBoundarySummands

/-! SOURCE ONLY. The residue-unit test uses the ORIGINAL global unit, so its
scalar lift may be the actual unit on every affine chart. The original product
boundary is then exactly the original dual-row boundary. This does not evaluate
its trace and introduces no new cone or normalization map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField Finset
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.CechRes
open ArithCoh.Faltings.RRSupportedProduct ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  {J : Type} [LinearOrder J] [Fintype J] (O : OpenSys C.X.toTopCat J)

private theorem canonicalUnitScalarLifts_over (j : J) :
    i.app (O.O {j}) (1 : Γ(C.X, O.O {j})) =
      D.presheaf.map (homOfLE
        (show i ⁻¹ᵁ O.O {j} ≤ i ⁻¹ᵁ O.O ∅ from
          fun _ hx => O.anti (empty_subset {j}) hx)).op
            (1 : Γ(D, i ⁻¹ᵁ O.O ∅)) := by
  simp only [map_one]

variable
  (w : Γ(restrictQuot i (arithmeticSerreTarget C (immersionIdealSheaf i) hI), O.O ∅))
  (v : ∀ I : Idx J 1, Γ(arithmeticSerreTarget C (immersionIdealSheaf i) hI, O.O I.1))
  (hv : ∀ j : J,
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf i) hI)).app (O.O {j})
        (v ⟨{j}, by simp⟩) =
      ArithCoh.Geom.moduleRes (restrictQuot i (arithmeticSerreTarget C (immersionIdealSheaf i) hI))
        (O.anti (empty_subset {j})) w)

/-- Equality of the actual original free-Cech representative maps, not merely
of abstract cohomology classes or dimensions. The lift v is unchanged. -/
theorem canonicalProduct_c_unit :
    canonicalProduct_c C i hI hO O (1 : Γ(D, i ⁻¹ᵁ O.O ∅)) w
      (fun _ => 1) v (canonicalUnitScalarLifts_over C i O) hv =
        canonicalDualBoundary C i hI hO O w v hv := by
  let S := canonicalDualInsertionRow C i hI hO
  let hS : (abelianRow S).ShortExact :=
    (canonicalDualInsertionRow_shortExact C i hI hO).map_of_exact
      (moduleSheafToAb C.X)
  letI : Mono (abelianRow S).f := hS.mono_f
  apply (cancel_mono (abelianRow S).f).1
  rw [canonicalProduct_c_inclusion]
  symm
  exact productBoundary_inclusion O S (fun _ => 1) v w _ hS

/-- The quotient H0 input is the literal original section w. -/
theorem canonicalProduct_q_unit :
    canonicalProduct_q C i hI O (1 : Γ(D, i ⁻¹ᵁ O.O ∅)) w =
      sectionMap O (restrictQuot i (arithmeticSerreTarget C (immersionIdealSheaf i) hI)) w := by
  unfold canonicalProduct_q canonicalSupportedProduct
  rw [one_smul]

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  for name in [
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_c_unit,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_q_unit] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
