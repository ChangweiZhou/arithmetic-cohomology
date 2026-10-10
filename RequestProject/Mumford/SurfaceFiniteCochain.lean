module

public import RequestProject.Mumford.SurfaceFiniteModel
public import RequestProject.SerreLambda.TwoTermCochainMaps

/-! The actual finite three-term models as genuine cochain quasi-isomorphisms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.Mumford.SurfaceFiniteCochain
open SurfaceFiniteModel

universe u
variable {R : Type u} [CommRing R]
  {C0 C1 C2 P0 P1 P2 : Type u}
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2]

def threeTermObjects : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R C0
  | 1 => ModuleCat.of R C1
  | 2 => ModuleCat.of R C2
  | _ + 3 => 0

def threeTermDifferential (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) :
    ∀ n, threeTermObjects (R := R) (C0 := C0) (C1 := C1) (C2 := C2) n ⟶
      threeTermObjects (R := R) (C0 := C0) (C1 := C1) (C2 := C2) (n + 1)
  | 0 => ModuleCat.ofHom d0
  | 1 => ModuleCat.ofHom d1
  | _ + 2 => 0

def threeTermCochain (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of _ (threeTermDifferential d0 d1) (fun n => by
    rcases n with _ | _ | n
    · exact ModuleCat.hom_ext hd
    · simp [threeTermDifferential]
    · simp [threeTermDifferential])

@[simp] theorem threeTermCochain_d_zero (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) :
    (threeTermCochain d0 d1 hd).d 0 1 = ModuleCat.ofHom d0 := by
  simp [threeTermCochain, CochainComplex.of, threeTermDifferential]

@[simp] theorem threeTermCochain_d_one (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) :
    (threeTermCochain d0 d1 hd).d 1 2 = ModuleCat.ofHom d1 := by
  simp [threeTermCochain, CochainComplex.of, threeTermDifferential]

variable {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {d0 : C0 →ₗ[R] C1} {d1 : C1 →ₗ[R] C2}
  (hp : p1 ∘ₗ p0 = 0) (hd : d1 ∘ₗ d0 = 0)
  (f : ThreeTermHom p0 p1 d0 d1)

def threeTermCochainMap : threeTermCochain p0 p1 hp ⟶ threeTermCochain d0 d1 hd where
  f
    | 0 => ModuleCat.ofHom f.f0
    | 1 => ModuleCat.ofHom f.f1
    | 2 => ModuleCat.ofHom f.f2
    | _ + 3 => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    rcases i with _ | _ | i
    · exact ModuleCat.hom_ext f.comm01
    · exact ModuleCat.hom_ext f.comm12
    · simp [threeTermCochain, CochainComplex.of, threeTermDifferential]

def initialHom : TwoTermHom p0 d0 :=
  { f0 := f.f0, f1 := f.f1, comm := f.comm01 }

def cyclesKernelEquiv (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) :
    LinearMap.ker (cyclesBoundary d0 d1 hd) ≃ₗ[R] LinearMap.ker d0 :=
  LinearEquiv.ofEq _ _ (LinearMap.ker_codRestrict _ _ _)

theorem initialHom_H0map_eq : (initialHom f).H0map =
    (cyclesKernelEquiv d0 d1 hd).toLinearMap ∘ₗ (f.cyclesHom hp hd).H0map ∘ₗ
      (cyclesKernelEquiv p0 p1 hp).symm.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

def h0Data (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hd : d1 ∘ₗ d0 = 0) :
    ((threeTermCochain d0 d1 hd).sc' 0 0 1).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsLimitKernelFork _
    (by simp [HomologicalComplex.sc'])
    (ModuleCat.kernelCone (ModuleCat.ofHom d0)) (ModuleCat.kernelIsLimit _)

def h2Data (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hd : d1 ∘ₗ d0 = 0) :
    ((threeTermCochain d0 d1 hd).sc' 1 2 3).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork _
    (by simp [HomologicalComplex.sc', threeTermCochain, CochainComplex.of,
      threeTermDifferential])
    (ModuleCat.cokernelCocone (ModuleCat.ofHom d1)) (ModuleCat.cokernelIsColimit _)

def h0MapData :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (.up ℕ) 0 0 1).map
        (threeTermCochainMap hp hd f)) (h0Data p0 p1 hp) (h0Data d0 d1 hd) where
  φK := ModuleCat.ofHom (initialHom f).H0map
  φH := ModuleCat.ofHom (initialHom f).H0map
  commi := by rfl
  commf' := by simp [h0Data]
  commπ := by simp [h0Data]

def h1MapData :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (.up ℕ) 0 1 2).map
        (threeTermCochainMap hp hd f))
      ((threeTermCochain p0 p1 hp).sc' 0 1 2).moduleCatLeftHomologyData
      ((threeTermCochain d0 d1 hd).sc' 0 1 2).moduleCatLeftHomologyData where
  φK := ModuleCat.ofHom f.cyclesMap
  φH := ModuleCat.ofHom (f.cyclesHom hp hd).H1map
  commi := by rfl
  commf' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x) f.comm01.symm
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def h2MapData :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (.up ℕ) 1 2 3).map
        (threeTermCochainMap hp hd f)) (h2Data p0 p1 hp) (h2Data d0 d1 hd) where
  φK := ModuleCat.ofHom f.f2
  φH := ModuleCat.ofHom f.H2map
  commi := by simp [h2Data, threeTermCochainMap]
  commf' := by
    apply ModuleCat.hom_ext
    exact f.comm12.symm
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- The already proved comparisons induce the actual categorical all-degree
quasi-isomorphism, with the final cokernel retained. -/
theorem threeTermCochainMap_quasiIso
    (h01 : IsQuasiIso (f.cyclesHom hp hd)) (h2 : Function.Bijective f.H2map) :
    QuasiIso (threeTermCochainMap hp hd f) := by
  have h0 : Function.Bijective (initialHom f).H0map := by
    rw [initialHom_H0map_eq hp hd f]
    exact (cyclesKernelEquiv d0 d1 hd).bijective.comp
      (h01.1.comp (cyclesKernelEquiv p0 p1 hp).symm.bijective)
  constructor
  intro n
  rcases n with _ | _ | _ | n
  · rw [CochainComplex.quasiIsoAt₀_iff, (h0MapData hp hd f).quasiIso_iff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h0
  · rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp), (h1MapData hp hd f).quasiIso_iff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h01.2
  · rw [quasiIsoAt_iff' _ 1 2 3 (by simp) (by simp), (h2MapData hp hd f).quasiIso_iff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr h2
  · apply (quasiIsoAt_iff_exactAt _ _ ?_).mpr
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (ModuleCat R))
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (ModuleCat R))

variable (d0 d1)

def finiteModelCochain (M : FiniteThreeTermModel d0 d1 hd) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  threeTermCochain M.differential01 M.differential12 M.square_zero

def finiteModelCochainMap (M : FiniteThreeTermModel d0 d1 hd) :
    finiteModelCochain d0 d1 hd M ⟶ threeTermCochain d0 d1 hd :=
  threeTermCochainMap M.square_zero hd M.toC

theorem finiteModelCochainMap_quasiIso (M : FiniteThreeTermModel d0 d1 hd) :
    QuasiIso (finiteModelCochainMap d0 d1 hd M) :=
  threeTermCochainMap_quasiIso M.square_zero hd M.toC M.quasiIso01 M.quasiIso2

end ArithCoh.Mumford.SurfaceFiniteCochain
