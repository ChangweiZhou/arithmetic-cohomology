module

public import RequestProject.Mumford.SurfaceDeterminantInsertion
public import RequestProject.Mumford.SurfaceCartierIntersection
public import RequestProject.Mumford.FiniteNormSquare
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fourth determinant difference from actual three-term restriction models

Two successive degreewise exact Cartier restriction rows reduce a four-vertex
surface determinant line to its actual intersection model. Degree two and the
existing signed insertion maps are retained in both reductions. Four such
reductions give the sixteen-vertex fourth difference. Actual module/cochain
identifications of the supported intersection models identify their determinants
with top exterior powers, and the actual finite norm square constructs the final
evaluation map.

The endpoint over a field needs actual finite projective three-term complexes,
actual degreewise rows, and actual degree-zero intersection models. It does not
assume a determinant comparison or Picard identity. Producing these finite models
and their rows from the geometric sheaf Cartier sequences on a particular proper
surface remains a separate geometric obligation. General integral-base transport
from supported determinant lattices to exterior powers is also not asserted here.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open Module

universe u

namespace ArithCoh.Mumford.SurfaceFourthDifference

open SurfaceDeterminantInsertion DRR.PairingMaps

section TensorInstances

variable {R : Type u} [CommRing R]

/-- Construct the actual native tensor group while its four factors are abstract. -/
def nativeNormGroup {A B C D : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] :
    AddCommGroup ((A ⊗[R] B) ⊗[R] (Module.Dual R C ⊗[R] Module.Dual R D)) :=
  TensorProduct.addCommGroup (R := R) (M := A ⊗[R] B)
    (N := Module.Dual R C ⊗[R] Module.Dual R D)

/-- The actual four-factor cross-effect as a bundled tensor module. -/
def crossEffectModuleCat (A0 B0 C0 D0 : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R (CrossEffectLine R A0 B0 C0 D0)

/-- The actual tensor/dual difference as a bundled module. Bundling retains
the concrete tensor structures without repeatedly unfolding sixteen factors. -/
def normDifferenceModuleCat (A0 B0 C0 D0 : ModuleCat.{u} R) : ModuleCat.{u} R :=
  ModuleCat.of R ((A0 ⊗[R] B0) ⊗[R] (Module.Dual R C0 ⊗[R] Module.Dual R D0))

/-- Tensoring the four actual maps, with ordinary contravariant dual transport. -/
def normDifferenceMap {A0 B0 C0 D0 A1 B1 C1 D1 : ModuleCat.{u} R}
    (a : A0 ≃ₗ[R] A1) (b : B0 ≃ₗ[R] B1) (c : C0 ≃ₗ[R] C1) (d : D0 ≃ₗ[R] D1) :
    normDifferenceModuleCat A0 B0 C0 D0 ≃ₗ[R] normDifferenceModuleCat A1 B1 C1 D1 :=
  TensorProduct.congr (TensorProduct.congr a b)
    (TensorProduct.congr c.symm.dualMap d.symm.dualMap)

end TensorInstances

variable {K : Type u} [Field K]

/-- Field specialization, with scalar structures fixed before substituting
the sixteen actual surface factors. -/
def normDifferenceMapField {A0 B0 C0 D0 A1 B1 C1 D1 : ModuleCat.{u} K}
    (a : A0 ≃ₗ[K] A1) (b : B0 ≃ₗ[K] B1) (c : C0 ≃ₗ[K] C1) (d : D0 ≃ₗ[K] D1) :
    normDifferenceModuleCat A0 B0 C0 D0 ≃ₗ[K] normDifferenceModuleCat A1 B1 C1 D1 :=
  normDifferenceMap (R := K) a b c d

/-- A constructed determinant reduction retaining its actual two module objects. -/
structure DeterminantReduction where
  source : ModuleCat.{u} K
  target : ModuleCat.{u} K
  map : source ≃ₗ[K] target

/-- Bundle an already constructed actual equivalence without prescribing its module objects. -/
def reductionOfEquiv {A B : Type u} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (e : A ≃ₗ[K] B) : DeterminantReduction (K := K) where
  source := ModuleCat.of K A
  target := ModuleCat.of K B
  map := e

/-- The generic tensor module has the same actual native tensor carrier and structures. -/
theorem normDifferenceModuleCat_eq_native {A B C D : Type u}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D] :
    normDifferenceModuleCat (ModuleCat.of K A) (ModuleCat.of K B)
      (ModuleCat.of K C) (ModuleCat.of K D) =
      ModuleCat.of K ((A ⊗[K] B) ⊗[K] (Module.Dual K C ⊗[K] Module.Dual K D)) := rfl

/-- Assemble four constructed reductions while their module objects remain abstract. -/
def combineReductions (A B C D : DeterminantReduction (K := K)) :
    DeterminantReduction (K := K) where
  source := normDifferenceModuleCat A.source B.source C.source D.source
  target := normDifferenceModuleCat A.target B.target C.target D.target
  map := normDifferenceMapField A.map B.map C.map D.map

/-- Transport along equality of actual bundled module objects. -/
def moduleObjectEquiv {A B : ModuleCat.{u} K} (h : A = B) : A ≃ₗ[K] B := by
  subst B
  exact LinearEquiv.refl K A

/-- Compose actual bundled reductions using equality of their actual middle objects. -/
def composeReductions (A B : DeterminantReduction (K := K)) (h : A.target = B.source) :
    DeterminantReduction (K := K) where
  source := A.source
  target := B.target
  map := A.map.trans ((moduleObjectEquiv h).trans B.map)

/-- Coherence with equality of the two constructed reductions; the middle-object
equality proof does not affect the actual composite map. -/
theorem composeReductions_congr {A A' B B' : DeterminantReduction (K := K)}
    (hA : A' = A) (hB : B' = B) (h : A.target = B.source) (h' : A'.target = B'.source) :
    composeReductions A' B' h' = composeReductions A B h := by
  subst A'
  subst B'
  rfl

abbrev Model := IntegralSurfaceModel.{u,u,u} K K

/-- Four actual surface complexes, two first restrictions, and one second
restriction. Every row contains the actual degree-two row and both differential
commuting squares. No line isomorphism is a field of this data. -/
structure CartierModelSquare (point : Model (K := K)) where
  surface00 : Model (K := K)
  surface01 : Model (K := K)
  surface10 : Model (K := K)
  surface11 : Model (K := K)
  restriction0 : Model (K := K)
  restriction1 : Model (K := K)
  first0 : ExactSurfaceRows surface00 surface01 restriction0
  first1 : ExactSurfaceRows surface10 surface11 restriction1
  second : ExactSurfaceRows restriction0 restriction1 point

namespace CartierModelSquare

variable {point : Model (K := K)} (D : CartierModelSquare point)

/-- The actual four-vertex signed tensor/dual line. -/
def line : ModuleCat.{u} K := crossEffectModuleCat
  (ModuleCat.of K D.surface00.line) (ModuleCat.of K D.surface01.line)
  (ModuleCat.of K D.surface10.line) (ModuleCat.of K D.surface11.line)

/-- Two actual Cartier restrictions construct the determinant comparison. -/
def comparison : D.line ≃ₗ[K] point.line :=
  (crossEffect (R := K) (A := D.surface00.line) (B := D.surface01.line)
    (C := D.restriction0.line) (D := D.surface10.line) (E := D.surface11.line)
    (F := D.restriction1.line)
    (canonicalInsert D.surface00 D.surface01 D.restriction0 D.first0)
    (canonicalInsert D.surface10 D.surface11 D.restriction1 D.first1)).trans
    (quotient (R := K) (A := D.restriction0.line) (B := D.restriction1.line)
      (C := point.line) (canonicalInsert D.restriction0 D.restriction1 point D.second))

/-- The explicit construction with all nine actual integral section choices. -/
def comparisonWithSections
    (a0 : D.first0.row0.Section) (a1 : D.first0.row1.Section) (a2 : D.first0.row2.Section)
    (b0 : D.first1.row0.Section) (b1 : D.first1.row1.Section) (b2 : D.first1.row2.Section)
    (c0 : D.second.row0.Section) (c1 : D.second.row1.Section) (c2 : D.second.row2.Section) :
    D.line ≃ₗ[K] point.line :=
  (crossEffect (R := K) (A := D.surface00.line) (B := D.surface01.line)
    (C := D.restriction0.line) (D := D.surface10.line) (E := D.surface11.line)
    (F := D.restriction1.line)
    (insert D.surface00 D.surface01 D.restriction0 D.first0 a0 a1 a2)
    (insert D.surface10 D.surface11 D.restriction1 D.first1 b0 b1 b2)).trans
    (quotient (R := K) (A := D.restriction0.line) (B := D.restriction1.line)
      (C := point.line) (insert D.restriction0 D.restriction1 point D.second c0 c1 c2))

/-- All nine integral splitting choices disappear as equality of actual maps. -/
theorem comparison_eq_withSections
    (a0 : D.first0.row0.Section) (a1 : D.first0.row1.Section) (a2 : D.first0.row2.Section)
    (b0 : D.first1.row0.Section) (b1 : D.first1.row1.Section) (b2 : D.first1.row2.Section)
    (c0 : D.second.row0.Section) (c1 : D.second.row1.Section) (c2 : D.second.row2.Section) :
    D.comparison = D.comparisonWithSections a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
  unfold comparison comparisonWithSections
  rw [canonicalInsert_eq_insert _ _ _ _ a0 a1 a2,
    canonicalInsert_eq_insert _ _ _ _ b0 b1 b2,
    canonicalInsert_eq_insert _ _ _ _ c0 c1 c2]

end CartierModelSquare

/-- Actual cochain data for a supported finite module. Degrees one and two are
identified with the actual zero module; no determinant-line map is supplied. -/
structure SupportedPointModel (T : Type u) [AddCommGroup T] [Module K T] where
  model : Model (K := K)
  term0 : model.term0 ≃ₗ[K] T
  term1 : model.term1 ≃ₗ[K] PUnit
  term2 : model.term2 ≃ₗ[K] PUnit

/-- A field-valued invertible lattice is the whole field, proved from its unit property. -/
theorem fieldLattice_eq_top (I : (Submodule K K)ˣ) : (I : Submodule K K) = ⊤ := by
  apply (IsSimpleOrder.eq_bot_or_eq_top (I : Submodule K K)).resolve_left
  exact I.ne_zero

/-- The actual scalar-coordinate identification of a retained field lattice. -/
def fieldLatticeEquiv (I : (Submodule K K)ˣ) : I ≃ₗ[K] K :=
  LinearEquiv.ofBijective (I : Submodule K K).subtype
    ⟨Subtype.val_injective, fun x => ⟨⟨x, fieldLattice_eq_top I ▸ Submodule.mem_top⟩, rfl⟩⟩

namespace SupportedPointModel

variable {T : Type u} [AddCommGroup T] [Module K T]
  (D : SupportedPointModel (K := K) T) {n : ℕ}

/-- Degree one has rank zero because its actual module is the zero module. -/
theorem rank1_eq_zero : D.model.frame1.rank = 0 := by
  let b : Basis (Fin D.model.frame1.rank) K PUnit :=
    D.model.frame1.basis.map ((TensorProduct.lid K D.model.term1).trans D.term1)
  simpa using Fintype.card_congr
    (b.indexEquiv (Basis.empty PUnit : Basis (Fin 0) K PUnit))

/-- Degree two has rank zero because its actual module is the zero module. -/
theorem rank2_eq_zero : D.model.frame2.rank = 0 := by
  let b : Basis (Fin D.model.frame2.rank) K PUnit :=
    D.model.frame2.basis.map ((TensorProduct.lid K D.model.term2).trans D.term2)
  simpa using Fintype.card_congr
    (b.indexEquiv (Basis.empty PUnit : Basis (Fin 0) K PUnit))

/-- The actual first differential vanishes, derived from the actual zero target. -/
theorem differential_eq_zero : D.model.differential = 0 := by
  apply LinearMap.ext
  intro x
  apply D.term1.injective
  exact Subsingleton.elim _ _

/-- The actual second differential vanishes, derived from the actual zero target. -/
theorem differential12_eq_zero : D.model.differential12 = 0 := by
  apply LinearMap.ext
  intro x
  apply D.term2.injective
  exact Subsingleton.elim _ _

/-- The actual degree-zero generic basis transported by the actual cochain identification. -/
def transportedBasis : Basis (Fin D.model.frame0.rank) K T :=
  D.model.frame0.basis.map ((TensorProduct.lid K D.model.term0).trans D.term0)

theorem rank_eq (b : Basis (Fin n) K T) : D.model.frame0.rank = n := by
  simpa using Fintype.card_congr (D.transportedBasis.indexEquiv b)

/-- Reindex the actual transported point basis; the auxiliary basis supplies only rank equality. -/
def determinantBasis (b : Basis (Fin n) K T) : Basis (Fin n) K T :=
  D.transportedBasis.reindex (finCongr (D.rank_eq b))

theorem determinantBasis_independent (b b' : Basis (Fin n) K T) :
    D.determinantBasis b' = D.determinantBasis b := rfl

/-- Exterior comparison constructed from actual point cochain data and retained lattice coordinates. -/
def exteriorComparison (b : Basis (Fin n) K T) : D.model.line ≃ₗ[K] (⋀[K]^n T) :=
  (D.model.coordinates.trans
    (fieldLatticeEquiv ((D.model.frame0.lattice * D.model.frame1.lattice⁻¹) *
      D.model.frame2.lattice))).trans
    (FiniteNormSquare.detCoordinate (D.determinantBasis b)).symm

/-- The normalization is the actual transported degree-zero determinant vector,
with the original three-term determinant coordinate as its scalar. -/
theorem exteriorComparison_apply (b : Basis (Fin n) K T) (z : D.model.line) :
    D.exteriorComparison b z = (D.model.coordinates z : K) •
      FiniteNormSquare.detVector (D.determinantBasis b) := rfl

/-- All three original tensor coordinates are visible. The higher terms are
genuinely zero by the preceding rank and differential theorems. -/
theorem exteriorComparison_tensor (b : Basis (Fin n) K T)
    (x : (D.model.frame0.lattice : Submodule K K))
    (φ : Module.Dual K D.model.frame1.lattice)
    (z : (D.model.frame2.lattice : Submodule K K)) :
    D.exteriorComparison b ((x ⊗ₜ[K] φ) ⊗ₜ[K] z) =
      (((x : K) * ((SerreLambda.inverseLatticeDual D.model.frame1.lattice).symm φ : K)) * z) •
        FiniteNormSquare.detVector (D.determinantBasis b) := rfl

theorem exteriorComparison_basis_independent (b b' : Basis (Fin n) K T) :
    D.exteriorComparison b' = D.exteriorComparison b := rfl

end SupportedPointModel

section FiniteIntersection

variable {B P Q : Type u} [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  [Module.Invertible B P] [Module.Invertible B Q] {n : ℕ}

/-- Actual data for the four finite intersection models and their sixteen surface vertices. -/
structure FourthDifferenceData where
  pointPQ : SupportedPointModel (K := K) (P ⊗[B] Q)
  pointB : SupportedPointModel (K := K) B
  pointP : SupportedPointModel (K := K) P
  pointQ : SupportedPointModel (K := K) Q
  squarePQ : CartierModelSquare pointPQ.model
  squareB : CartierModelSquare pointB.model
  squareP : CartierModelSquare pointP.model
  squareQ : CartierModelSquare pointQ.model

namespace FourthDifferenceData

variable (D : FourthDifferenceData (K := K) (B := B) (P := P) (Q := Q))

/-- The sixteen-vertex fourth difference, with all surface determinant factors present. -/
def line : ModuleCat.{u} K := normDifferenceModuleCat
  D.squarePQ.line D.squareB.line D.squareP.line D.squareQ.line

def comparisonPQ (b : Basis (Fin n) K B) : D.squarePQ.line ≃ₗ[K] (⋀[K]^n (P ⊗[B] Q)) :=
  D.squarePQ.comparison.trans (D.pointPQ.exteriorComparison
    (FiniteNormSquare.frameBasis b
      (FiniteNormSquare.tensorFrame (FiniteNormSquare.invertibleFrame b)
        (FiniteNormSquare.invertibleFrame b))))

def comparisonB (b : Basis (Fin n) K B) : D.squareB.line ≃ₗ[K] (⋀[K]^n B) :=
  D.squareB.comparison.trans (D.pointB.exteriorComparison b)

def comparisonP (b : Basis (Fin n) K B) : D.squareP.line ≃ₗ[K] (⋀[K]^n P) :=
  D.squareP.comparison.trans (D.pointP.exteriorComparison
    (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b)))

def comparisonQ (b : Basis (Fin n) K B) : D.squareQ.line ≃ₗ[K] (⋀[K]^n Q) :=
  D.squareQ.comparison.trans (D.pointQ.exteriorComparison
    (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b)))

/-- The actual four top exterior factors on the finite intersection algebra. -/
def intersectionLine : ModuleCat.{u} K := normDifferenceModuleCat
  (ModuleCat.of K (⋀[K]^n (P ⊗[B] Q))) (ModuleCat.of K (⋀[K]^n B))
  (ModuleCat.of K (⋀[K]^n P)) (ModuleCat.of K (⋀[K]^n Q))

/-- The actual first reduction bundled after its smaller map has been constructed. -/
def reductionPQ (b : Basis (Fin n) K B) : DeterminantReduction (K := K) where
  source := D.squarePQ.line
  target := ModuleCat.of K (⋀[K]^n (P ⊗[B] Q))
  map := D.comparisonPQ b

def reductionB (b : Basis (Fin n) K B) : DeterminantReduction (K := K) where
  source := D.squareB.line
  target := ModuleCat.of K (⋀[K]^n B)
  map := D.comparisonB b

def reductionP (b : Basis (Fin n) K B) : DeterminantReduction (K := K) where
  source := D.squareP.line
  target := ModuleCat.of K (⋀[K]^n P)
  map := D.comparisonP b

def reductionQ (b : Basis (Fin n) K B) : DeterminantReduction (K := K) where
  source := D.squareQ.line
  target := ModuleCat.of K (⋀[K]^n Q)
  map := D.comparisonQ b

def intersectionReduction (b : Basis (Fin n) K B) : DeterminantReduction (K := K) :=
  combineReductions (D.reductionPQ b) (D.reductionB b) (D.reductionP b) (D.reductionQ b)

/-- Actual two-Cartier reduction of the complete sixteen-vertex line. -/
def intersectionComparison (b : Basis (Fin n) K B) : D.line ≃ₗ[K]
    intersectionLine (K := K) (B := B) (P := P) (Q := Q) (n := n) :=
  (D.intersectionReduction b).map

theorem intersectionComparison_basis_independent (b b' : Basis (Fin n) K B) :
    D.intersectionComparison b' = D.intersectionComparison b := rfl

end FourthDifferenceData

end FiniteIntersection

section Evaluation

variable {T : Type u} [AddCommGroup T] [Module K T] {n : ℕ}

/-- Actual ordinary evaluation of the top exterior line and its ordinary dual. -/
def exteriorEvaluation (b : Basis (Fin n) K T) :
    ((⋀[K]^n T) ⊗[K] Module.Dual K (⋀[K]^n T)) ≃ₗ[K] K := by
  letI : Module.Invertible K (⋀[K]^n T) :=
    Module.Invertible.congr (FiniteNormSquare.detCoordinate b).symm
  exact (TensorProduct.comm K _ _).trans (Module.Invertible.linearEquiv K _)

@[simp] theorem exteriorEvaluation_tmul (b : Basis (Fin n) K T)
    (x : ⋀[K]^n T) (φ : Module.Dual K (⋀[K]^n T)) :
    exteriorEvaluation b (x ⊗ₜ[K] φ) = φ x := rfl

theorem exteriorEvaluation_basis_independent (b b' : Basis (Fin n) K T) :
    exteriorEvaluation b' = exteriorEvaluation b := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x φ
  rfl

end Evaluation

section FourthDifference

variable {B P Q : Type u} [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  [Module.Invertible B P] [Module.Invertible B Q] {n : ℕ}

/-- The actual finite norm square followed by actual dual evaluation. -/
def normEvaluation (b : Basis (Fin n) K B) :
    (((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ⊗[K]
      (Module.Dual K (⋀[K]^n P) ⊗[K] Module.Dual K (⋀[K]^n Q))) ≃ₗ[K] K :=
  (TensorProduct.congr (FiniteNormSquare.finiteNormSquareCanonical (P := P) (Q := Q) b)
    (LinearEquiv.refl K _)).trans
    ((TensorProduct.tensorTensorTensorComm K (⋀[K]^n P) (⋀[K]^n Q)
      (Module.Dual K (⋀[K]^n P)) (Module.Dual K (⋀[K]^n Q))).trans
      ((TensorProduct.congr
        (exteriorEvaluation (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b)))
        (exteriorEvaluation (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b)))).trans
          (TensorProduct.lid K K)))

theorem normEvaluation_basis_independent (b b' : Basis (Fin n) K B) :
    normEvaluation (P := P) (Q := Q) b' = normEvaluation b := by
  unfold normEvaluation
  rw [FiniteNormSquare.finiteNormSquareCanonical_basis_independent b b',
    exteriorEvaluation_basis_independent
      (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b))
      (FiniteNormSquare.frameBasis b' (FiniteNormSquare.invertibleFrame b')),
    exteriorEvaluation_basis_independent
      (FiniteNormSquare.frameBasis b (FiniteNormSquare.invertibleFrame b))
      (FiniteNormSquare.frameBasis b' (FiniteNormSquare.invertibleFrame b'))]

/-- The actual finite norm square and dual evaluation, bundled with their retained source. -/
def normReduction (b : Basis (Fin n) K B) : DeterminantReduction (K := K) := by
  letI : AddCommGroup
      (((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ⊗[K]
        (Module.Dual K (⋀[K]^n P) ⊗[K] Module.Dual K (⋀[K]^n Q))) :=
    nativeNormGroup (R := K) (A := ⋀[K]^n (P ⊗[B] Q)) (B := ⋀[K]^n B)
      (C := ⋀[K]^n P) (D := ⋀[K]^n Q)
  exact reductionOfEquiv (K := K)
    (A := (((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ⊗[K]
      (Module.Dual K (⋀[K]^n P) ⊗[K] Module.Dual K (⋀[K]^n Q)))) (B := K)
    (normEvaluation (K := K) (B := B) (P := P) (Q := Q) (n := n) b)

theorem normReduction_source (b : Basis (Fin n) K B) :
    (normReduction (K := K) (B := B) (P := P) (Q := Q) (n := n) b).source =
      FourthDifferenceData.intersectionLine (K := K) (B := B) (P := P) (Q := Q) (n := n) := by
  exact (normDifferenceModuleCat_eq_native (K := K)
    (A := ⋀[K]^n (P ⊗[B] Q)) (B := ⋀[K]^n B)
    (C := ⋀[K]^n P) (D := ⋀[K]^n Q)).symm

theorem normReduction_basis_independent (b b' : Basis (Fin n) K B) :
    normReduction (K := K) (B := B) (P := P) (Q := Q) (n := n) b' =
      normReduction (K := K) (B := B) (P := P) (Q := Q) (n := n) b := by
  unfold normReduction
  rw [normEvaluation_basis_independent b b']

/-- The actual fourth-difference equivalence constructed from rows, cochain data and the norm square. -/
def fourthDifference
    (D : FourthDifferenceData (K := K) (B := B) (P := P) (Q := Q))
    (b : Basis (Fin n) K B) : DeterminantReduction (K := K) :=
  composeReductions (D.intersectionReduction b)
    (normReduction (K := K) (B := B) (P := P) (Q := Q) (n := n) b)
    (normReduction_source (K := K) (B := B) (P := P) (Q := Q) (n := n) b).symm

/-- The actual source is exactly the retained original sixteen-factor line. -/
theorem fourthDifference_source
    (D : FourthDifferenceData (K := K) (B := B) (P := P) (Q := Q))
    (b : Basis (Fin n) K B) : (fourthDifference D b).source = D.line := rfl

/-- The actual target is the scalar module, so the stored map is an actual trivialization. -/
theorem fourthDifference_target
    (D : FourthDifferenceData (K := K) (B := B) (P := P) (Q := Q))
    (b : Basis (Fin n) K B) : (fourthDifference D b).target = ModuleCat.of K K := rfl

/-- The finite intersection algebra basis does not affect the resulting actual map. -/
theorem fourthDifference_basis_independent
    (D : FourthDifferenceData (K := K) (B := B) (P := P) (Q := Q))
    (b b' : Basis (Fin n) K B) : fourthDifference D b' = fourthDifference D b := by
  have h : D.intersectionReduction b' = D.intersectionReduction b := rfl
  unfold fourthDifference
  exact composeReductions_congr h
    (normReduction_basis_independent (K := K) (B := B) (P := P) (Q := Q) b b') _ _

end FourthDifference

end ArithCoh.Mumford.SurfaceFourthDifference
