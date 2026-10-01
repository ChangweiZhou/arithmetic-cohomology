module

public import RequestProject.SheafCohomology.CoeffSheaf
public import RequestProject.Geometry.TwoChartGluing

/-!
# The coefficient sheaf `Hom_R(N, F)` as a sheaf of `𝒪_X`-modules

Let `X` be a scheme, `F : X.Modules` a sheaf of `𝒪_X`-modules and `ρ` an action of a commutative
ring `R` on `F` by `𝒪_X`-linear endomorphisms (`ModulesRAction`).  For an `R`-module `N`, the
abelian sheaf `Hom_R(N, F)` of `CoeffSheaf.lean` is a sheaf of `𝒪_X`-modules, with
`(g • φ)(ν) = g • φ(ν)` (well defined because `ρ(r)` is `𝒪_X`-linear).  This gives the actual
object `coeffModule ρ N : X.Modules`, whose underlying abelian sheaf is *by definition* the abelian
coefficient sheaf (`coeffModule_toSheaf`, `rfl`), so the cohomology results of
`CoeffSheaf.lean` apply to it verbatim.

The evaluation and coordinate maps are `𝒪_X`-linear (`evalModuleHom`, `coordModuleHom`), and for
`N = R^∨ = Hom_R(R, R)` evaluation at `id` is an isomorphism `Hom_R(R^∨, F) ≅ F` of sheaves of
`𝒪_X`-modules (`coeffModuleDualSelfIso`).
-/

@[expose] public section

noncomputable section

universe u v

namespace ArithCoh.SheafCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {X : Scheme.{u}} {R : Type v} [CommRing R]

/-- An action of `R` on a sheaf of `𝒪_X`-modules by `𝒪_X`-linear endomorphisms. -/
structure ModulesRAction (R : Type v) [CommRing R] (F : X.Modules) where
  /-- The endomorphism by which `r` acts. -/
  act : R → (F ⟶ F)
  act_one : act 1 = 𝟙 F
  act_mul : ∀ r s, act (r * s) = act s ≫ act r
  act_add : ∀ r s, act (r + s) = act r + act s

variable {F : X.Modules} (ρ : ModulesRAction R F) (N : Type u) [AddCommGroup N] [Module R N]

/-- The underlying action on the abelian sheaf of `F`. -/
def ModulesRAction.toAb : SheafRAction R ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) where
  act r := (SheafOfModules.toSheaf X.ringCatSheaf).map (ρ.act r)
  act_one := by rw [ρ.act_one, CategoryTheory.Functor.map_id]
  act_mul r s := by rw [ρ.act_mul, CategoryTheory.Functor.map_comp]
  act_add r s := by rw [ρ.act_add, CategoryTheory.Functor.map_add]

/-- Sections of the abelian sheaf of `F` are sections of `F`. -/
abbrev secF {W : X.Opens} (x : ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).val.obj (op W)) :
    F.val.obj (op W) := x

/-- The `Γ(X, W)`-action on sections of the abelian sheaf of `F`. -/
def osmul {W : X.Opens} (g : Γ(X, W))
    (x : ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).val.obj (op W)) :
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).val.obj (op W) :=
  g • secF x

/-- `𝒪_X`-linearity of the action on sections. -/
lemma ModulesRAction.smul_osmul (W : X.Opens) (r : R) (g : Γ(X, W))
    (x : ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).val.obj (op W)) :
    ρ.toAb.smul W r (osmul g x) = osmul g (ρ.toAb.smul W r x) :=
  ((ρ.act r).val.app (op W)).hom.map_smul g x

/-- The `Γ(X, W)`-action on sections of `Hom_R(N, F)` over `W`. -/
def coeffOSmul (W : X.Opens) (g : Γ(X, W)) (φ : coeffSub ρ.toAb N W) : coeffSub ρ.toAb N W :=
  ⟨{ toFun := fun ν => osmul g (φ.1 ν)
     map_zero' := by
       change g • secF (φ.1 0) = 0
       rw [map_zero]; exact smul_zero g
     map_add' := fun ν μ => by
       change g • secF (φ.1 (ν + μ)) = g • secF (φ.1 ν) + g • secF (φ.1 μ)
       rw [map_add]; exact smul_add g _ _ },
    fun r ν => by
      change osmul g (φ.1 (r • ν)) = _
      rw [coeffSub_smul]
      exact (ρ.smul_osmul W r g (φ.1 ν)).symm⟩

@[simp] lemma coeffOSmul_apply (W : X.Opens) (g : Γ(X, W)) (φ : coeffSub ρ.toAb N W) (ν : N) :
    (coeffOSmul ρ N W g φ).1 ν = osmul g (φ.1 ν) := rfl

instance coeffOModule (W : X.Opens) : Module Γ(X, W) (coeffSub ρ.toAb N W) where
  smul := coeffOSmul ρ N W
  one_smul φ := Subtype.ext (AddMonoidHom.ext fun ν => one_smul _ (secF (φ.1 ν)))
  mul_smul g h φ := Subtype.ext (AddMonoidHom.ext fun ν => mul_smul g h (secF (φ.1 ν)))
  smul_zero g := Subtype.ext (AddMonoidHom.ext fun _ =>
    show (g • (0 : F.val.obj (op W)) : F.val.obj (op W)) = 0 from smul_zero g)
  smul_add g φ ψ := Subtype.ext (AddMonoidHom.ext fun ν =>
    smul_add g (secF (φ.1 ν)) (secF (ψ.1 ν)))
  add_smul g h φ := Subtype.ext (AddMonoidHom.ext fun ν => add_smul g h (secF (φ.1 ν)))
  zero_smul φ := Subtype.ext (AddMonoidHom.ext fun ν => zero_smul _ (secF (φ.1 ν)))

lemma coeff_smul_apply (W : X.Opens) (g : Γ(X, W)) (φ : coeffSub ρ.toAb N W) (ν : N) :
    (g • φ).1 ν = osmul g (φ.1 ν) := rfl

instance coeffModuleInst (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.val.obj W) ((coeffPresheaf ρ.toAb N).obj W) :=
  inferInstanceAs (Module Γ(X, W.unop) (coeffSub ρ.toAb N W.unop))

/-- The presheaf of `𝒪_X`-modules `Hom_R(N, F)`. -/
def coeffPresheafOfModules : PresheafOfModules X.ringCatSheaf.val :=
  PresheafOfModules.ofPresheaf (coeffPresheaf ρ.toAb N) (by
    intro W W' f g φ
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ν
    change F.val.map f (g • secF (φ.1 ν)) = X.ringCatSheaf.val.map f g • F.val.map f (secF (φ.1 ν))
    exact PresheafOfModules.map_smul F.val f g (φ.1 ν))

/-- **The coefficient sheaf `Hom_R(N, F)` as a sheaf of `𝒪_X`-modules**, an actual object of
`X.Modules`. -/
def coeffModule : X.Modules where
  val := coeffPresheafOfModules ρ N
  isSheaf := coeffPresheaf_isSheaf ρ.toAb N

/-- The abelian sheaf underlying `coeffModule ρ N` is the abelian coefficient sheaf. -/
theorem coeffModule_toSheaf :
    (SheafOfModules.toSheaf X.ringCatSheaf).obj (coeffModule ρ N) = coeffSheaf ρ.toAb N := rfl

@[simp] lemma coeffModule_sections (W : X.Opens) :
    ((coeffModule ρ N).val.obj (op W) : Type u) = coeffSub ρ.toAb N W := rfl

/-- Evaluation at `ν`, as a morphism of sheaves of `𝒪_X`-modules `Hom_R(N, F) ⟶ F`. -/
def evalModuleHom (ν : N) : coeffModule ρ N ⟶ F :=
  ⟨PresheafOfModules.homMk (evalHom ρ.toAb N ν).val (fun _ _ _ => rfl)⟩

/-- The coordinate map `c_λ`, as a morphism of sheaves of `𝒪_X`-modules `F ⟶ Hom_R(N, F)`. -/
def coordModuleHom (l : N →ₗ[R] R) : F ⟶ coeffModule ρ N :=
  ⟨PresheafOfModules.homMk (coordHom ρ.toAb N l).val (fun W g x => by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ν
    exact ρ.smul_osmul W.unop (l ν) g x)⟩

lemma toSheaf_evalModuleHom (ν : N) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (evalModuleHom ρ N ν) = evalHom ρ.toAb N ν := rfl

lemma toSheaf_coordModuleHom (l : N →ₗ[R] R) :
    (SheafOfModules.toSheaf X.ringCatSheaf).map (coordModuleHom ρ N l) = coordHom ρ.toAb N l :=
  rfl

/-- **`Hom_R(R^∨, F) ≅ F`** as sheaves of `𝒪_X`-modules: evaluation at `id ∈ R^∨`, with inverse
`x ↦ (ψ ↦ ψ(1) · x)`. -/
def coeffModuleDualSelfIso {R : Type u} [CommRing R] {F : X.Modules} (ρ : ModulesRAction R F) :
    coeffModule ρ (Module.Dual R R) ≅ F where
  hom := evalModuleHom ρ _ LinearMap.id
  inv := coordModuleHom ρ _ (Module.Dual.eval R R 1)
  hom_inv_id := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    rw [CategoryTheory.Functor.map_comp, toSheaf_evalModuleHom, toSheaf_coordModuleHom,
      CategoryTheory.Functor.map_id]
    apply Sheaf.hom_ext
    ext W φ
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ψ
    change ρ.toAb.smul W.unop (ψ 1) (φ.1 LinearMap.id) = φ.1 ψ
    rw [← coeffSub_smul]
    congr 1
    ext
    simp
  inv_hom_id := by
    apply (SheafOfModules.toSheaf X.ringCatSheaf).map_injective
    rw [CategoryTheory.Functor.map_comp, toSheaf_evalModuleHom, toSheaf_coordModuleHom,
      CategoryTheory.Functor.map_id]
    rw [coordHom_comp_evalHom]
    change ρ.toAb.act 1 = _
    rw [ρ.toAb.act_one]

end ArithCoh.SheafCoh
