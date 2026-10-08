module

public import RequestProject.Archimedean.ComplexFibreSmoothLineCechContraction
public import RequestProject.BaseLinear.CechNaturality

/-!
# Intrinsic complex scalars on actual holomorphic line-sheaf cohomology

Scalar multiplication is an actual endomorphism of the ModuleCat sheaf on
every analytic open and commutes with the unchanged restriction maps. After
forgetting scalars, its Ext functoriality defines the complex vector-space
structure on derived holomorphic sheaf cohomology. This action is not
transported across any Dolbeault or other cohomology comparison.

The same scalar acts on all three actual Dolbeault sheaves. Naturality of
the genuine extension class proves complex linearity of the connecting map
on every analytic open. No finiteness, GAGA, or Hodge theorem is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance holomorphicLineCohomologyScalarsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (F G : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of (ComplexRationalPoint C σ)))

/-- Multiplication by a constant on the actual module sheaf, with its actual
restriction maps. -/
def complexFibreModuleSheafScalar (a : ℂ) : F ⟶ F :=
  ⟨{ app := fun Ω => ModuleCat.ofHom (a • (LinearMap.id : F.val.obj Ω →ₗ[ℂ] F.val.obj Ω))
     naturality := by
       intro Ω Ξ f
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro s
       exact ((F.val.map f).hom.map_smul a s).symm }⟩

@[simp] theorem complexFibreModuleSheafScalar_apply (a : ℂ)
    (Ω : (Opens (ComplexRationalPoint C σ))ᵒᵖ) (s : F.val.obj Ω) :
    (complexFibreModuleSheafScalar C σ F a).val.app Ω s = a • s := rfl

theorem complexFibreModuleSheafScalar_one :
    complexFibreModuleSheafScalar C σ F 1 = 𝟙 F := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact one_smul ℂ s

theorem complexFibreModuleSheafScalar_mul (a b : ℂ) :
    complexFibreModuleSheafScalar C σ F (a * b) =
      complexFibreModuleSheafScalar C σ F b ≫ complexFibreModuleSheafScalar C σ F a := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact mul_smul a b s

theorem complexFibreModuleSheafScalar_add (a b : ℂ) :
    complexFibreModuleSheafScalar C σ F (a + b) =
      complexFibreModuleSheafScalar C σ F a + complexFibreModuleSheafScalar C σ F b := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact add_smul a b s

theorem complexFibreModuleSheafScalar_zero :
    complexFibreModuleSheafScalar C σ F 0 = 0 := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact zero_smul ℂ s

/-- Scalar multiplication commutes with every genuine morphism of the
actual module sheaves. -/
theorem complexFibreModuleSheafScalar_naturality (ψ : F ⟶ G) (a : ℂ) :
    complexFibreModuleSheafScalar C σ F a ≫ ψ =
      ψ ≫ complexFibreModuleSheafScalar C σ G a := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext Ω
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (ψ.val.app Ω).hom.map_smul a s

/-- The actual scalar endomorphism with only its complex module structure
forgotten. -/
abbrev complexFibreModuleSheafScalarAdditive (a : ℂ) :
    (complexFibreLineForgetAdditive C σ).obj F ⟶
      (complexFibreLineForgetAdditive C σ).obj F :=
  (complexFibreLineForgetAdditive C σ).map (complexFibreModuleSheafScalar C σ F a)

/-- The intrinsic scalar action on derived cohomology of any actual complex
module sheaf. It is induced by Ext functoriality in the sheaf. -/
def complexFibreModuleSheafCohomologyModule (q : ℕ)
    (Ω : Opens (ComplexRationalPoint C σ)) :
    Module ℂ (((complexFibreLineForgetAdditive C σ).obj F).H' q Ω) where
  smul a x := H'map (complexFibreModuleSheafScalarAdditive C σ F a) q Ω x
  one_smul x := by
    change H'map ((complexFibreLineForgetAdditive C σ).map
      (complexFibreModuleSheafScalar C σ F 1)) q Ω x = x
    rw [complexFibreModuleSheafScalar_one, CategoryTheory.Functor.map_id]
    exact H'map_id _ _ _ x
  mul_smul a b x := by
    change H'map ((complexFibreLineForgetAdditive C σ).map
      (complexFibreModuleSheafScalar C σ F (a * b))) q Ω x =
      H'map (complexFibreModuleSheafScalarAdditive C σ F a) q Ω
        (H'map (complexFibreModuleSheafScalarAdditive C σ F b) q Ω x)
    rw [complexFibreModuleSheafScalar_mul, CategoryTheory.Functor.map_comp]
    exact H'map_comp _ _ _ _ x
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul a b x := by
    change H'map ((complexFibreLineForgetAdditive C σ).map
      (complexFibreModuleSheafScalar C σ F (a + b))) q Ω x =
      H'map (complexFibreModuleSheafScalarAdditive C σ F a) q Ω x +
        H'map (complexFibreModuleSheafScalarAdditive C σ F b) q Ω x
    rw [complexFibreModuleSheafScalar_add, CategoryTheory.Functor.map_add]
    exact H'map_add _ _ _ _ x
  zero_smul x := by
    change H'map ((complexFibreLineForgetAdditive C σ).map
      (complexFibreModuleSheafScalar C σ F 0)) q Ω x = 0
    rw [complexFibreModuleSheafScalar_zero, CategoryTheory.Functor.map_zero]
    exact H'map_zero _ _ _ _ x

/-- The canonical complex vector-space structure on actual derived
holomorphic line-sheaf cohomology. -/
instance complexFibreHolomorphicLineSheafHModule (q : ℕ)
    (Ω : Opens (ComplexRationalPoint C σ)) :
    Module ℂ ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q Ω) :=
  complexFibreModuleSheafCohomologyModule C σ
    (complexFibreHolomorphicLineSheaf C σ hSmooth L) q Ω

/-- The scalar action is literally composition with the degree-zero Ext
class of the actual scalar sheaf endomorphism. -/
theorem complexFibreHolomorphicLineSheafH_smul_def (q : ℕ)
    (Ω : Opens (ComplexRationalPoint C σ)) (a : ℂ)
    (x : (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q Ω) :
    a • x = H'map (complexFibreModuleSheafScalarAdditive C σ
      (complexFibreHolomorphicLineSheaf C σ hSmooth L) a) q Ω x := rfl

/-- Degree-zero derived cohomology identifies complex linearly with actual
holomorphic sections, by naturality of H⁰ and the intrinsic scalar action. -/
def complexFibreHolomorphicLineH0EquivSections (Ω : Opens (ComplexRationalPoint C σ)) :
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 Ω ≃ₗ[ℂ]
      complexFibreOpenHolomorphicLineSubmodule C σ hSmooth L Ω where
  __ := H0AddEquiv (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L) Ω
  map_smul' a x := by
    exact H0AddEquiv_comp_mk₀ Ω x
      (complexFibreModuleSheafScalarAdditive C σ
        (complexFibreHolomorphicLineSheaf C σ hSmooth L) a)

/-- The same actual scalar endomorphism on all three terms of the genuine
module-valued Dolbeault short complex. -/
def complexFibreLineDolbeaultScalar (a : ℂ) :
    complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L ⟶
      complexFibreLineDolbeaultSheafShortComplex C σ hSmooth L where
  τ₁ := complexFibreModuleSheafScalar C σ _ a
  τ₂ := complexFibreModuleSheafScalar C σ _ a
  τ₃ := complexFibreModuleSheafScalar C σ _ a
  comm₁₂ := complexFibreModuleSheafScalar_naturality C σ _ _ _ a
  comm₂₃ := complexFibreModuleSheafScalar_naturality C σ _ _ _ a

/-- The actual scalar endomorphism of the additive short exact sequence. -/
def complexFibreAdditiveDolbeaultScalar (a : ℂ) :
    complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L ⟶
      complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L :=
  (complexFibreLineForgetAdditive C σ).mapShortComplex.map
    (complexFibreLineDolbeaultScalar C σ hSmooth L a)

/-- Naturality of the true extension class makes the actual Dolbeault
connecting map complex linear on every analytic open. -/
theorem complexFibreLineConnectingSections_smul (hL : LocallyRankOne L)
    (Ω : Opens (ComplexRationalPoint C σ)) (a : ℂ)
    (s : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω) :
    connectingSections (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL) Ω
        (a • s) =
      a • connectingSections (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL) Ω s := by
  exact (connectingSections_naturality
    (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL)
    (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL)
    (complexFibreAdditiveDolbeaultScalar C σ hSmooth L a) Ω s).symm

/-- The genuine connecting map, bundled with its proved complex linearity. -/
def complexFibreLineConnectingSectionsLinear (hL : LocallyRankOne L)
    (Ω : Opens (ComplexRationalPoint C σ)) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L Ω →ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 Ω where
  __ := connectingSections (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL) Ω
  map_smul' := complexFibreLineConnectingSections_smul C σ hSmooth L hL Ω

end ArithCoh.Archimedean
