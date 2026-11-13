import FaltingsOrderedRelativeRectangleComparison

/-! # Row Z15 `hdual` (R3) step 3: FRR's rectangle tensor comparison with the base ring replaced (worker wF1)

FRR's `RelativeRectangle.tensorModuleEquiv f g E U hU ⊤ _ : Γ(Y, ⊤) ⊗_R Γ(E, U) ≃ Γ(coefficient, U ×_R Y)`
(rr/FaltingsOrderedRelativeRectangleComparison.lean:283), with
* the base ring `Γ(Y, ⊤)` replaced by a ring `S` through a ring isomorphism `ψ : S ≃+* Γ(Y, ⊤)` compatible with `R`
  (for `Y = Spec S`: `ψ = ΓSpecIso⁻¹`);
* the rectangle `first⁻¹ U ⊓ projection⁻¹ ⊤` replaced by any open `W` equal to it;
* `S` acting on `Γ(coefficient, W)` through `ψ` and the projection.

`frrR3Tensor`, `frrR3Tensor_tmul`, **`frrR3Tensor_restrict`** (from FRR's `tensorModuleEquiv_restrict_curve`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open ArithCoh.Archimedean.H1BaseChange ArithCoh.Archimedean.H1BaseChange.RelativeRectangle

namespace ArithCoh.Faltings.Zeta
variable {R : Type} [CommRing R] {X Y : Scheme} (f : X ⟶ Spec (CommRingCat.of R))
  (g : Y ⟶ Spec (CommRingCat.of R)) (S : Type) [CommRing S] [Algebra R S] (ψ : S ≃+* Γ(Y, ⊤))

/-- `S → Γ(total, W)`: `ψ` followed by the projection. -/
abbrev frrR3ScalarHom (W : (total f g).Opens) : S →+* Γ(total f g, W) :=
  ((projection f g).appLE ⊤ W le_top).hom.comp (ψ : S →+* Γ(Y, ⊤))

/-- `ψ` as an `R`-linear map. -/
def frrR3PsiLin (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r)) :
    letI := g.sectionsAlgebra ⊤
    S ≃ₗ[R] Γ(Y, ⊤) := by
  letI := g.sectionsAlgebra ⊤
  exact { ψ.toAddEquiv with
    map_smul' := fun r s => by
      change ψ (r • s) = r • ψ s
      rw [Algebra.smul_def, map_mul, hψ, Algebra.smul_def] }

variable (hY : IsAffineOpen (⊤ : Y.Opens)) (E : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
  [(E.restrict hU.fromSpec).IsQuasicoherent]
include hY hU

/-- The additive comparison `S ⊗_R Γ(E, U) ≃+ Γ(coefficient E, W)`. -/
def frrR3TensorAdd (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r))
    {W : (total f g).Opens} (hW : rectangle f g U ⊤ = W) :
    letI := f.sectionsAlgebra U
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    S ⊗[R] Γ(E, U) ≃+ Γ(coefficient f g E, W) := by
  letI := f.sectionsAlgebra U
  letI := g.sectionsAlgebra ⊤
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module Γ(Y, ⊤) Γ(coefficient f g E, rectangle f g U ⊤) :=
    Module.compHom _ ((projection f g).appLE ⊤ (rectangle f g U ⊤) inf_le_right).hom
  exact ((TensorProduct.congr (frrR3PsiLin g S ψ hψ) (LinearEquiv.refl R Γ(E, U))).toAddEquiv.trans
    (tensorModuleEquiv f g E U hU ⊤ (hY)).toAddEquiv).trans
    ((coefficient f g E).presheaf.mapIso (eqToIso hW.symm).op).addCommGroupIsoToAddEquiv

set_option maxRecDepth 20000 in
theorem frrR3TensorAdd_tmul (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r))
    {W : (total f g).Opens} (hW : rectangle f g U ⊤ = W) (s : S) (m : Γ(E, U)) :
    letI := f.sectionsAlgebra U
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    frrR3TensorAdd f g S ψ hY E hU hψ hW (s ⊗ₜ m) =
      (coefficient f g E).presheaf.map (eqToHom hW.symm).op
        (letI := g.sectionsAlgebra ⊤;
          letI : Module Γ(Y, ⊤) Γ(coefficient f g E, rectangle f g U ⊤) :=
            Module.compHom _ ((projection f g).appLE ⊤ (rectangle f g U ⊤) inf_le_right).hom;
          tensorModuleEquiv f g E U hU ⊤ (hY) (ψ s ⊗ₜ m)) := rfl

set_option maxRecDepth 20000 in
/-- **The comparison, `S`-linearly.** -/
def frrR3Tensor (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r))
    {W : (total f g).Opens} (hW : rectangle f g U ⊤ = W) :
    letI := f.sectionsAlgebra U
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module S Γ(coefficient f g E, W) := Module.compHom _ (frrR3ScalarHom f g S ψ W)
    S ⊗[R] Γ(E, U) ≃ₗ[S] Γ(coefficient f g E, W) := by
  letI := f.sectionsAlgebra U
  letI := g.sectionsAlgebra ⊤
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module S Γ(coefficient f g E, W) := Module.compHom _ (frrR3ScalarHom f g S ψ W)
  letI : Module Γ(Y, ⊤) Γ(coefficient f g E, rectangle f g U ⊤) :=
    Module.compHom _ ((projection f g).appLE ⊤ (rectangle f g U ⊤) inf_le_right).hom
  refine { frrR3TensorAdd f g S ψ hY E hU hψ hW with map_smul' := fun c x => ?_ }
  change frrR3TensorAdd f g S ψ hY E hU hψ hW (c • x) = c • frrR3TensorAdd f g S ψ hY E hU hψ hW x
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul s m =>
    change frrR3TensorAdd f g S ψ hY E hU hψ hW ((c * s) ⊗ₜ m) = c • frrR3TensorAdd f g S ψ hY E hU hψ hW (s ⊗ₜ m)
    rw [frrR3TensorAdd_tmul, frrR3TensorAdd_tmul, map_mul, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      LinearEquiv.map_smul]
    change _ = (((projection f g).appLE ⊤ W le_top).hom (ψ c) : Γ(total f g, W)) •
      (_ : Γ(coefficient f g E, W))
    change (coefficient f g E).presheaf.map (eqToHom hW.symm).op
        ((((projection f g).appLE ⊤ (rectangle f g U ⊤) inf_le_right).hom (ψ c) :
          Γ(total f g, rectangle f g U ⊤)) • _) = _
    rw [Scheme.Modules.map_smul]
    congr 1
    exact congrArg (fun z => z.hom (ψ c)) ((projection f g).appLE_map (U := ⊤) (V := rectangle f g U ⊤)
      inf_le_right (eqToHom hW.symm).op)

theorem frrR3Tensor_tmul (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r))
    {W : (total f g).Opens} (hW : rectangle f g U ⊤ = W) (s : S) (m : Γ(E, U)) :
    letI := f.sectionsAlgebra U
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module S Γ(coefficient f g E, W) := Module.compHom _ (frrR3ScalarHom f g S ψ W)
    frrR3Tensor f g S ψ hY E hU hψ hW (s ⊗ₜ m) = frrR3TensorAdd f g S ψ hY E hU hψ hW (s ⊗ₜ m) := rfl

/-- **Restriction** (FRR's `tensorModuleEquiv_restrict_curve`). -/
theorem frrR3Tensor_restrict (hψ : ∀ r, ψ (algebraMap R S r) = (letI := g.sectionsAlgebra ⊤; algebraMap R Γ(Y, ⊤) r))
    {U' : X.Opens} (h : U' ≤ U) (hU' : IsAffineOpen U') [(E.restrict hU'.fromSpec).IsQuasicoherent]
    {W W' : (total f g).Opens} (hW : rectangle f g U ⊤ = W) (hW' : rectangle f g U' ⊤ = W') (hWW : W' ≤ W)
    (x : letI := f.sectionsAlgebra U
      letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
      S ⊗[R] Γ(E, U)) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra U'
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R Γ(E, U') := Module.compHom _ (algebraMap R Γ(X, U'))
    (coefficient f g E).presheaf.map (homOfLE hWW).op (frrR3TensorAdd f g S ψ hY E hU hψ hW x) =
      frrR3TensorAdd f g S ψ hY E hU' hψ hW' ((baseLinearSectionRestriction f E h).lTensor S x) := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra U'
  letI := g.sectionsAlgebra ⊤
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module R Γ(E, U') := Module.compHom _ (algebraMap R Γ(X, U'))
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    rw [LinearMap.lTensor_tmul, frrR3TensorAdd_tmul, frrR3TensorAdd_tmul]
    have hc := tensorModuleEquiv_restrict_curve f g E h hU hU' ⊤ (hY) (ψ s ⊗ₜ m)
    rw [LinearMap.lTensor_tmul] at hc
    rw [← hc]
    erw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl

end ArithCoh.Faltings.Zeta
