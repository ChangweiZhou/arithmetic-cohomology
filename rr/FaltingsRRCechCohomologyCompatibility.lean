module
public import FaltingsRRSheafCechComplexCompatibility
public import RequestProject.PNCohomology.CechDerivedComparisonCore
public import RequestProject.PNCohomology.CechDerivedNaturalityCore
public import Mathlib.LinearAlgebra.Isomorphisms
/-! UNCOMPILED import-compatibility preparation for the fixed arithmetic-to-complex H0/H1 comparison inside RR. Original declarations and proof bodies are unchanged. Existing accepted core and compatibility owners are used to avoid duplicate declarations. This file is not a checked theorem or an RR proof. -/
/-! The positive-degree cohomology of the actual base-linear Cech complex,
identified through the accepted Cech-to-Ext class map. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.CechSys ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι] [Fintype ι]
variable {R : Type} [CommRing R]
variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
variable (ρ : SheafRAction R F) (O : OpenSys X ι)
/-- Genuine cycles of fixed cardinality in the actual Cech differential. -/
abbrev baseCechCycles (n : ℕ) := LinearMap.ker (concentratedDifferential (baseCechSystem ρ O) n)
instance baseCechCyclesAddCommGroup (n : ℕ) : AddCommGroup (baseCechCycles ρ O n) :=
  Submodule.addCommGroup _
instance baseCechCyclesModule (n : ℕ) : Module R (baseCechCycles ρ O n) :=
  Submodule.module _
/-- The cycle proof is literally vanishing of the accepted differential. -/
theorem baseCechCycles_closed {n : ℕ} (c : baseCechCycles ρ O n) :
    (sys F O).d c.val.val = 0 := congrArg Subtype.val c.property
/-- The boundary map with codomain the actual cycle submodule. -/
def baseCechBoundary (n : ℕ) :
    concentratedCochains (baseCechSystem ρ O) n →ₗ[R] baseCechCycles ρ O (n+1) where
  toFun b := ⟨concentratedDifferential (baseCechSystem ρ O) n b, by
    apply Subtype.ext
    exact (baseCechSystem ρ O).d_d b.val⟩
  map_add' b c := Subtype.ext ((concentratedDifferential (baseCechSystem ρ O) n).map_add b c)
  map_smul' r b := Subtype.ext ((concentratedDifferential (baseCechSystem ρ O) n).map_smul r b)
variable [EnoughInjectives (Sh X)] [HasExt.{0} (Sh X)]
variable (hcov : O.O ∅ ≤ ⨆ i, O.O {i})
/-- The accepted actual Cech-to-Ext class map, with its canonical base action. -/
def baseCechClass (m : ℕ) : baseCechCycles ρ O (m+2) →ₗ[R] RH ρ (m+1) (O.O ∅) where
  toFun c := cechClass O hcov m c.val.val c.val.property (baseCechCycles_closed ρ O c)
  map_add' c d := cechClass_add m c.val.val d.val.val c.val.property d.val.property
    (baseCechCycles_closed ρ O c) (baseCechCycles_closed ρ O d)
  map_smul' r c := by
    change cechClass O hcov m (mapCochain (ρ.act r) O c.val.val) _ _ =
      H'map (ρ.act r) (m+1) (O.O ∅) (cechClass O hcov m c.val.val _ _)
    exact cechClass_map (O := O) (hcov := hcov) (ρ.act r) m c.val.val _ _
variable (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
include hacyc
theorem baseCechClass_surjective (m : ℕ) : Function.Surjective (baseCechClass ρ O hcov m) := by
  intro x
  obtain ⟨c, hc, hdc, he⟩ := cechClass_surjective (O := O) (hcov := hcov) hacyc m x
  exact ⟨⟨⟨c, hc⟩, Subtype.ext hdc⟩, he⟩
theorem baseCechClass_eq_zero_iff (m : ℕ) (c : baseCechCycles ρ O (m+2)) :
    baseCechClass ρ O hcov m c = 0 ↔
      ∃ b : (baseCechSystem ρ O).Cochain,
        (baseCechSystem ρ O).Conc (m+1) b ∧ (baseCechSystem ρ O).d b = c.val.val :=
  cechClass_eq_zero_iff (O := O) (hcov := hcov) hacyc m c.val.val c.val.property
    (baseCechCycles_closed ρ O c)
/-- The kernel is exactly the boundary submodule, with no finiteness hypothesis. -/
theorem baseCechClass_ker (m : ℕ) :
    LinearMap.ker (baseCechClass ρ O hcov m) = LinearMap.range (baseCechBoundary ρ O (m+1)) := by
  ext c
  rw [LinearMap.mem_ker, baseCechClass_eq_zero_iff ρ O hcov hacyc]
  constructor
  · rintro ⟨b, hb, hdb⟩
    exact ⟨⟨b, hb⟩, Subtype.ext (Subtype.ext hdb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.val, b.property, rfl⟩
/-- Positive Cech cohomology is canonically the accepted base-linear Ext cohomology. -/
def baseCechCohomologyEquiv (m : ℕ) :
    (baseCechCycles ρ O (m+2) ⧸ LinearMap.range (baseCechBoundary ρ O (m+1))) ≃ₗ[R]
      RH ρ (m+1) (O.O ∅) :=
  (Submodule.quotEquivOfEq _ _ (baseCechClass_ker ρ O hcov hacyc m).symm).trans
    ((baseCechClass ρ O hcov m).quotKerEquivOfSurjective
      (baseCechClass_surjective ρ O hcov hacyc m))
/-- The comparison sends the class of an actual cocycle to the accepted Cech class. -/
theorem baseCechCohomologyEquiv_mk (m : ℕ) (c : baseCechCycles ρ O (m+2)) :
    baseCechCohomologyEquiv ρ O hcov hacyc m (Submodule.Quotient.mk c) =
      cechClass O hcov m c.val.val c.val.property (baseCechCycles_closed ρ O c) := by
  simp only [baseCechCohomologyEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
end ArithCoh.PNSerre
