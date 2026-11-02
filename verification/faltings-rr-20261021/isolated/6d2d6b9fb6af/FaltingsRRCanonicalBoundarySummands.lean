import FaltingsRRCanonicalSupportedBoundary
import FaltingsRRCanonicalProductContraction

/- Private exact representative attachment. SOURCE ONLY / UNCOMPILED.
Both summands use actual original-row kernel lifts from the original free
Cech resolution. No section boundary or trace equality is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField Finset
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.CechRes
open ArithCoh.Faltings.RRSupportedProduct ArithCoh.TwistGeneration
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X) [IsClosedImmersion i]
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  {J : Type} [LinearOrder J] [Fintype J] (O : OpenSys C.X.toTopCat J)

private abbrev scalarRow : ShortComplex C.X.Modules :=
  ShortComplex.kernelSequence (structureSheafMap i)
private theorem scalarRow_shortExact : (abelianRow (scalarRow C i)).ShortExact := by
  letI : Epi (scalarRow C i).g := structureSheafMap_epi i
  letI : PreservesFiniteColimits (moduleSheafToAb C.X) :=
    moduleSheafToAb_preservesFiniteColimits C.X
  exact (ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact (structureSheafMap i))
    inferInstance inferInstance).map_of_exact (moduleSheafToAb C.X)

variable
  (a : Γ(D, i ⁻¹ᵁ O.O ∅))
  (w : Γ(restrictQuot i (arithmeticSerreTarget C (immersionIdealSheaf i) hI), O.O ∅))
  (b : ∀ I : Idx J 1, Γ(C.X, O.O I.1))
  (v : ∀ I : Idx J 1, Γ(arithmeticSerreTarget C (immersionIdealSheaf i) hI, O.O I.1))
  (hb : ∀ j : J, i.app (O.O {j}) (b ⟨{j}, by simp⟩) =
    D.presheaf.map (homOfLE
      (show i ⁻¹ᵁ O.O {j} ≤ i ⁻¹ᵁ O.O ∅ from fun _ hx => O.anti (empty_subset {j}) hx)).op a)
  (hv : ∀ j : J,
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf i) hI)).app (O.O {j})
        (v ⟨{j}, by simp⟩) =
      ArithCoh.Geom.moduleRes (restrictQuot i (arithmeticSerreTarget C (immersionIdealSheaf i) hI))
        (O.anti (empty_subset {j})) w)

include hb in
private theorem scalarLocalProducts_over (j : J) :
    (scalarRow C i).g.app (O.O {j})
      ((1 : Γ(C.X, O.O {j})) •
        (show Γ((scalarRow C i).X₂, O.O {j}) from b ⟨{j}, by simp⟩)) =
    sres (modAb (scalarRow C i).X₃) (O.anti (empty_subset {j}))
      (show Γ((scalarRow C i).X₃, O.O ∅) from a) := by
  rw [one_smul]
  exact hb j

include hv in
private theorem dualLocalProducts_over (j : J) :
    (canonicalDualInsertionRow C i hI hO).g.app (O.O {j})
      ((1 : Γ(C.X, O.O {j})) • v ⟨{j}, by simp⟩) =
    sres (modAb (canonicalDualInsertionRow C i hI hO).X₃)
      (O.anti (empty_subset {j})) w := by
  rw [one_smul]
  exact hv j

/-- Actual original ideal-row boundary of the chosen scalar lifts. -/
def canonicalScalarBoundary : ArithCoh.CechRes.K O 2 ⟶ modAb (immersionIdealSheaf i) :=
  productBoundary O (scalarRow C i) (fun _ => 1)
    (fun I => (show Γ((scalarRow C i).X₂, O.O I.1) from b I))
    (show Γ((scalarRow C i).X₃, O.O ∅) from a)
    (scalarLocalProducts_over C i O a b hb) (scalarRow_shortExact C i)

/-- Actual original dual-row boundary of the chosen target(I) lifts. -/
def canonicalDualBoundary : ArithCoh.CechRes.K O 2 ⟶
    modAb (canonicalDualInsertionRow C i hI hO).X₁ :=
  productBoundary O (canonicalDualInsertionRow C i hI hO) (fun _ => 1) v w
    (dualLocalProducts_over C i hI hO O w v hv)
    ((canonicalDualInsertionRow_shortExact C i hI hO).map_of_exact (moduleSheafToAb C.X))

/-- The first summand's ideal section has exactly the original scalar difference. -/
theorem canonicalScalarBoundary_pair {r s : J} (hrs : r < s) :
    (immersionIdealInclusion i).app (O.O {r,s})
      (toCoch O 2 (canonicalScalarBoundary C i O a b hb) {r,s}) =
    C.X.presheaf.map (homOfLE (O.anti (show {s} ⊆ ({r,s} : Finset J) by simp))).op
        (b ⟨{s}, by simp⟩) -
      C.X.presheaf.map (homOfLE (O.anti (show {r} ⊆ ({r,s} : Finset J) by simp))).op
        (b ⟨{r}, by simp⟩) := by
  have h := congrArg (fun u => toCoch O 2 u {r,s})
    (productBoundary_inclusion O (scalarRow C i) (fun _ => 1)
      (fun I => (show Γ((scalarRow C i).X₂, O.O I.1) from b I))
      (show Γ((scalarRow C i).X₃, O.O ∅) from a)
      (scalarLocalProducts_over C i O a b hb) (scalarRow_shortExact C i))
  dsimp only at h
  rw [toCoch_comp, toCoch_d] at h
  change (immersionIdealInclusion i).app (O.O {r,s}) _ =
    (sys (modAb (scalarRow C i).X₂) O).d _ {r,s} at h
  rw [System.d_pair _ _ hrs, productLift_component, productLift_component] at h
  simpa only [one_smul] using h

/-- The second summand's target(O) section has exactly the original dual difference. -/
theorem canonicalDualBoundary_pair {r s : J} (hrs : r < s) :
    (canonicalDualInsertionRow C i hI hO).f.app (O.O {r,s})
      (toCoch O 2 (canonicalDualBoundary C i hI hO O w v hv) {r,s}) =
    sres (modAb (arithmeticSerreTarget C (immersionIdealSheaf i) hI))
      (O.anti (show {s} ⊆ ({r,s} : Finset J) by simp)) (v ⟨{s}, by simp⟩) -
    sres (modAb (arithmeticSerreTarget C (immersionIdealSheaf i) hI))
      (O.anti (show {r} ⊆ ({r,s} : Finset J) by simp)) (v ⟨{r}, by simp⟩) := by
  have h := congrArg (fun u => toCoch O 2 u {r,s})
    (productBoundary_inclusion O (canonicalDualInsertionRow C i hI hO) (fun _ => 1) v w
      (dualLocalProducts_over C i hI hO O w v hv)
      ((canonicalDualInsertionRow_shortExact C i hI hO).map_of_exact (moduleSheafToAb C.X)))
  dsimp only at h
  rw [toCoch_comp, toCoch_d] at h
  change (canonicalDualInsertionRow C i hI hO).f.app (O.O {r,s}) _ =
    (sys (modAb (arithmeticSerreTarget C (immersionIdealSheaf i) hI)) O).d _ {r,s} at h
  rw [System.d_pair _ _ hrs, productLift_component, productLift_component] at h
  simpa only [one_smul] using h

/-- The actual original Cartier product boundary is the two actual cone
summands, inside target(O) itself. All three cochains are original K² maps. -/
theorem canonicalProduct_c_twoSummands {r s : J} (hrs : r < s) :
    toCoch O 2 (canonicalProduct_c C i hI hO O a w b v hb hv) {r,s} =
      (show Γ(C.X, O.O {r,s}) from C.X.presheaf.map
        (homOfLE (O.anti (show {r} ⊆ ({r,s} : Finset J) by simp))).op
          (b ⟨{r}, by simp⟩)) •
        (show Γ((canonicalDualInsertionRow C i hI hO).X₁, O.O {r,s}) from
          toCoch O 2 (canonicalDualBoundary C i hI hO O w v hv) {r,s}) +
      (canonicalIdealContraction C i hI hO).app (O.O {r,s})
        (sheafTensorSection _ _ (O.O {r,s})
          ((show Γ(immersionIdealSheaf i, O.O {r,s}) from
              toCoch O 2 (canonicalScalarBoundary C i O a b hb) {r,s}) ⊗ₜ[Γ(C.X, O.O {r,s})]
            (show Γ(arithmeticSerreTarget C (immersionIdealSheaf i) hI, O.O {r,s}) from
              sres (modAb (arithmeticSerreTarget C (immersionIdealSheaf i) hI))
                (O.anti (show {s} ⊆ ({r,s} : Finset J) by simp)) (v ⟨{s}, by simp⟩)))) := by
  apply canonicalProduct_twoSummands C i hI hO (O.O {r,s})
  · exact canonicalScalarBoundary_pair C i O a b hb hrs
  · exact canonicalDualBoundary_pair C i hI hO O w v hv hrs
  · have h := congrArg (fun u => toCoch O 2 u {r,s})
      (canonicalProduct_c_inclusion C i hI hO O a w b v hb hv)
    dsimp only at h
    rw [toCoch_comp, toCoch_d] at h
    change (canonicalDualInsertionRow C i hI hO).f.app (O.O {r,s}) _ =
      (sys (modAb (arithmeticSerreTarget C (immersionIdealSheaf i) hI)) O).d _ {r,s} at h
    rw [System.d_pair _ _ hrs] at h
    change _ = sres _ _ (toCoch O 1 (productLift O _ b v) {s}) -
      sres _ _ (toCoch O 1 (productLift O _ b v) {r}) at h
    rw [productLift_component, productLift_component] at h
    let M := arithmeticSerreTarget C (immersionIdealSheaf i) hI
    let br : Γ(C.X, O.O {r}) := b ⟨{r}, by simp⟩
    let bs : Γ(C.X, O.O {s}) := b ⟨{s}, by simp⟩
    let vr : Γ(M, O.O {r}) := v ⟨{r}, by simp⟩
    let vs : Γ(M, O.O {s}) := v ⟨{s}, by simp⟩
    let hr : O.O {r,s} ≤ O.O {r} := O.anti (by simp)
    let hs : O.O {r,s} ≤ O.O {s} := O.anti (by simp)
    have hr_res := Scheme.Modules.map_smul M (homOfLE hr) br vr
    have hs_res := Scheme.Modules.map_smul M (homOfLE hs) bs vs
    have hr_map (z : Γ(M, O.O {r})) :
        sres (modAb M) hr z = M.presheaf.map (homOfLE hr).op z := rfl
    have hs_map (z : Γ(M, O.O {s})) :
        sres (modAb M) hs z = M.presheaf.map (homOfLE hs).op z := rfl
    change _ = sres (modAb M) hs (show Γ(M, O.O {s}) from bs • vs) -
      sres (modAb M) hr (show Γ(M, O.O {r}) from br • vr) at h
    simp only [hr_map, hs_map] at h
    rw [hs_res, hr_res] at h
    exact h
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names := [
    ``ArithCoh.Faltings.RiemannRochConstruction.canonicalScalarBoundary_pair,
    ``ArithCoh.Faltings.RiemannRochConstruction.canonicalDualBoundary_pair,
    ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_c_twoSummands]
  for name in names do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
