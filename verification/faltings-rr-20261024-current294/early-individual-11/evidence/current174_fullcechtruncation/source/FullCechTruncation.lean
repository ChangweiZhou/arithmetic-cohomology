module

public import RequestProject.SerreLambda.FullCechCohomology
public import Mathlib.Algebra.Homology.QuasiIso

/-! The actual smart-truncation inclusion, with its induced maps on homology. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open ZeroObject
open ArithCoh.CechSys ArithCoh.PNSerre ArithCoh.SheafCoh

namespace ArithCoh.SerreLambda

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]

/-- A literal two-term cochain complex in degrees zero and one. -/
def twoTermCochainX (P0 P1 : ModuleCat.{u} R) : ℕ → ModuleCat.{u} R
  | 0 => P0
  | 1 => P1
  | _ + 2 => 0

def twoTermCochainD (d : P0 →ₗ[R] P1) :
    ∀ q, twoTermCochainX (ModuleCat.of R P0) (ModuleCat.of R P1) q ⟶
      twoTermCochainX (ModuleCat.of R P0) (ModuleCat.of R P1) (q + 1)
  | 0 => ModuleCat.ofHom d
  | _ + 1 => 0

def twoTermCochain (d : P0 →ₗ[R] P1) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of _ (twoTermCochainD d) (fun q => by
    cases q <;> simp [twoTermCochainD])

@[simp] theorem twoTermCochain_d_zero (d : P0 →ₗ[R] P1) :
    (twoTermCochain d).d 0 1 = ModuleCat.ofHom d := by
  simp [twoTermCochain, CochainComplex.of, twoTermCochainD]

@[simp] theorem twoTermCochain_d_succ (d : P0 →ₗ[R] P1) (q : ℕ) :
    (twoTermCochain d).d (q + 1) (q + 2) = 0 := by
  simp [twoTermCochain, CochainComplex.of, twoTermCochainD]

section Cech

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι]
  {R : Type} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (O : ArithCoh.SheafCech.OpenSys X ι)

/-- The source is precisely `C⁰ → Z¹`, extended by zero in degrees at least two. -/
abbrev fullCechTruncationComplex := twoTermCochain (baseCechBoundary ρ O 1)

/-- Identity in degree zero, the actual kernel inclusion in degree one, and zero thereafter. -/
def fullCechTruncationInclusion :
    fullCechTruncationComplex ρ O ⟶ sheafCechComplex ρ O where
  f
    | 0 => 𝟙 _
    | 1 => ModuleCat.ofHom (baseCechCycles ρ O 2).subtype
    | _ + 2 => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl
    | succ i =>
      cases i with
      | zero =>
        simp only [twoTermCochain_d_succ, zero_comp]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact x.property
      | succ i => simp [twoTermCochain, twoTermCochainD]

@[simp] theorem fullCechTruncationInclusion_f_zero :
    (fullCechTruncationInclusion ρ O).f 0 = 𝟙 _ := rfl

@[simp] theorem fullCechTruncationInclusion_f_one :
    (fullCechTruncationInclusion ρ O).f 1 =
      ModuleCat.ofHom (baseCechCycles ρ O 2).subtype := rfl

@[simp] theorem fullCechTruncationInclusion_f_ge_two (q : ℕ) :
    (fullCechTruncationInclusion ρ O).f (q + 2) = 0 := rfl

theorem fullCechTruncationInclusion_quasiIsoAt_zero :
    QuasiIsoAt (fullCechTruncationInclusion ρ O) 0 := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  haveI : Epi (((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map
      (fullCechTruncationInclusion ρ O)).τ₁) := by
    change Epi (𝟙 _)
    infer_instance
  haveI : IsIso (((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map
      (fullCechTruncationInclusion ρ O)).τ₂) := by
    change IsIso (𝟙 _)
    infer_instance
  haveI : Mono (((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map
      (fullCechTruncationInclusion ρ O)).τ₃) := by
    change Mono (ModuleCat.ofHom (baseCechCycles ρ O 2).subtype)
    exact (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
  apply ShortComplex.quasiIso_of_epi_of_isIso_of_mono

/-- In degree one the truncation has exactly the original cycle/boundary quotient. -/
def fullCechTruncationH1Data :
    ((fullCechTruncationComplex ρ O).sc' 0 1 2).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork _
    (by simp [HomologicalComplex.sc'])
    (ModuleCat.cokernelCocone (ModuleCat.ofHom (baseCechBoundary ρ O 1)))
    (ModuleCat.cokernelIsColimit _)

/-- The short-complex form of the actual inclusion in degree one. -/
def fullCechTruncationShortMap :
    (fullCechTruncationComplex ρ O).sc' 0 1 2 ⟶ fullCechShortComplex ρ O 0 :=
  (shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 1 2).map
    (fullCechTruncationInclusion ρ O) ≫ (fullCechShortComplexIso ρ O 0).hom

/-- The inclusion induces the identity on the actual cycle/boundary quotient. -/
def fullCechTruncationH1MapData :
    ShortComplex.LeftHomologyMapData (fullCechTruncationShortMap ρ O)
      (fullCechTruncationH1Data ρ O) (fullCechShortComplex ρ O 0).moduleCatLeftHomologyData where
  φK := 𝟙 _
  φH := 𝟙 _
  commi := by
    simp [fullCechTruncationShortMap, fullCechTruncationH1Data,
      fullCechShortComplexIso, fullCechTruncationInclusion]
    rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  commπ := by
    simp [fullCechTruncationH1Data, fullCechShortComplex,
      ShortComplex.moduleCatLeftHomologyData]
    rfl

theorem fullCechTruncationInclusion_quasiIsoAt_one :
    QuasiIsoAt (fullCechTruncationInclusion ρ O) 1 := by
  haveI h : ShortComplex.QuasiIso (fullCechTruncationShortMap ρ O) := by
    rw [(fullCechTruncationH1MapData ρ O).quasiIso_iff]
    change IsIso (𝟙 _)
    infer_instance
  rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp)]
  haveI : ShortComplex.QuasiIso
      ((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 1 2).map
        (fullCechTruncationInclusion ρ O) ≫ (fullCechShortComplexIso ρ O 0).hom) := h
  exact ShortComplex.quasiIso_of_comp_right _ (fullCechShortComplexIso ρ O 0).hom

/-- Concentration above degree one is a property of the actual source complex. -/
theorem fullCechTruncationComplex_exactAt (q : ℕ) (hq : 2 ≤ q) :
    (fullCechTruncationComplex ρ O).ExactAt q := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  apply ShortComplex.exact_of_isZero_X₂
  exact isZero_zero (ModuleCat R)

/-- The actual inclusion is a quasi-isomorphism as soon as the full complex has amplitude [0,1]. -/
theorem fullCechTruncationInclusion_quasiIso
    (h : ∀ q, 2 ≤ q → Subsingleton ((sheafCechComplex ρ O).homology q)) :
    QuasiIso (fullCechTruncationInclusion ρ O) := by
  constructor
  intro q
  rcases q with _ | _ | q
  · exact fullCechTruncationInclusion_quasiIsoAt_zero ρ O
  · exact fullCechTruncationInclusion_quasiIsoAt_one ρ O
  · rw [quasiIsoAt_iff_exactAt _ _ (fullCechTruncationComplex_exactAt ρ O _ (by omega))]
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    haveI := h (q + 2) (by omega)
    exact ModuleCat.isZero_of_subsingleton _

end Cech
end ArithCoh.SerreLambda
