import RequestProject.Deligne.ArithmeticCartierTensorSections
import RequestProject.Mumford.ExternalTensorSections

/-! Intrinsic tensor-pullback comparison on the SAME original Cartier divisor.
Private generic maps reuse ProductFactorSwapGeometry's TensorPullback
section; scalar verification is factored through abstract bilinearity before
instantiating the actual pushforward and pullback section modules. Only the original arithmetic-surface specialization
is exported; unrelated product-Cech and factor-swap owners are not imported.
The map and normalization use actual pullback adjunction/sheafification units.
Its isomorphism and comparison with chosen section frames remain separate. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Mumford.ExternalTensorSections
open scoped TensorProduct
namespace ArithCoh.Deligne
namespace TensorPullbackImplementation

-- Keep actual tensor sheaves opaque while checking the module-scalar fields;
-- their maps are used through the already checked tensor/unit API.
attribute [local irreducible] sheafTensor
section TensorPullback

variable {P X : Scheme.{0}} (u : P ⟶ X) (M N : X.Modules)

private theorem pushforwardSection_smul (H : P.Modules) (W : X.Opens)
    (r : Γ(X, W)) (z : Γ((Scheme.Modules.pushforward u).obj H, W)) :
    r • z = (u.app W r) • (show Γ(H, u ⁻¹ᵁ W) from z) := rfl

/-- The actual two pullback units give a balanced section tensor in the
genuine pushforward module, with its original source-ring action. -/
private def scalarTensorBilinear {R S A B A' B' T : Type*}
    [CommRing R] [CommRing S] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup A'] [Module S A']
    [AddCommGroup B'] [Module S B'] [AddCommGroup T] [Module R T] [Module S T]
    (σ : R →+* S) (f : A →+ A') (g : B →+ B')
    (hf : ∀ (r : R) (x : A), f (r • x) = σ r • f x)
    (hg : ∀ (r : R) (y : B), g (r • y) = σ r • g y)
    (t : A' ⊗[S] B' →ₗ[S] T) (ht : ∀ (r : R) (z : T), r • z = σ r • z) :
    A →ₗ[R] B →ₗ[R] T where
  toFun x := {
    toFun := fun y => t (f x ⊗ₜ[S] g y)
    map_add' y y' := by rw [map_add, TensorProduct.tmul_add, map_add]
    map_smul' r y := by
      rw [hg, TensorProduct.tmul_smul, map_smul, ← ht]
      rfl }
  map_add' x x' := by
    apply LinearMap.ext
    intro y
    change t (f (x + x') ⊗ₜ[S] g y) = _
    rw [map_add, TensorProduct.add_tmul, map_add]
    rfl
  map_smul' r x := by
    apply LinearMap.ext
    intro y
    change t (f (r • x) ⊗ₜ[S] g y) = r • t (f x ⊗ₜ[S] g y)
    rw [hf, ← TensorProduct.smul_tmul', map_smul, ← ht]

private def tensorPullbackBilinear (W : X.Opens) :
    Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W) →ₗ[Γ(X, W)]
      Γ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N)), W) := by
  let H := sheafTensor ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N)
  letI : Module Γ(P, u ⁻¹ᵁ W) Γ((Scheme.Modules.pushforward u).obj H, W) :=
    inferInstanceAs (Module Γ(P, u ⁻¹ᵁ W) Γ(H, u ⁻¹ᵁ W))
  have h := scalarTensorBilinear (R := Γ(X, W)) (S := Γ(P, u ⁻¹ᵁ W))
    (A := Γ(M, W)) (B := Γ(N, W))
    (A' := Γ((Scheme.Modules.pullback u).obj M, u ⁻¹ᵁ W))
    (B' := Γ((Scheme.Modules.pullback u).obj N, u ⁻¹ᵁ W))
    (T := Γ((Scheme.Modules.pushforward u).obj H, W))
    (u.app W).hom (serrePullbackSection u M W) (serrePullbackSection u N W)
    (serrePullbackSection_smul u M W) (serrePullbackSection_smul u N W)
    (sheafTensorSection ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N)
      (u ⁻¹ᵁ W)) (pushforwardSection_smul u H W)
  exact h

/-- The genuine tensor-unit map on module presheaves. -/
private def tensorPullbackPresheafUnit :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val ⟶
      ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N))).val where
  app W := by
    change ModuleCat.of Γ(X, W.unop) (Γ(M, W.unop) ⊗[Γ(X, W.unop)] Γ(N, W.unop)) ⟶
      ModuleCat.of Γ(X, W.unop) Γ((Scheme.Modules.pushforward u).obj
        (sheafTensor ((Scheme.Modules.pullback u).obj M)
          ((Scheme.Modules.pullback u).obj N)), W.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (tensorPullbackBilinear u M N W.unop))
  naturality {W W'} k := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    change sheafTensorSection _ _ (u ⁻¹ᵁ W'.unop)
      (serrePullbackSection u M W'.unop (M.presheaf.map k x) ⊗ₜ[Γ(P, u ⁻¹ᵁ W'.unop)]
        serrePullbackSection u N W'.unop (N.presheaf.map k y)) =
      (sheafTensor ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N)).presheaf.map
          (homOfLE (u.preimage_mono k.unop.le)).op
          (sheafTensorSection _ _ (u ⁻¹ᵁ W.unop)
            (serrePullbackSection u M W.unop x ⊗ₜ[Γ(P, u ⁻¹ᵁ W.unop)]
              serrePullbackSection u N W.unop y))
    rw [show k = (homOfLE k.unop.le).op from Subsingleton.elim _ _]
    rw [serrePullbackSection_res, serrePullbackSection_res, sheafTensorSection_res]

/-- Sheafification produces the actual tensor-unit sheaf morphism. -/
private def tensorPullbackUnit : sheafTensor M N ⟶
    (Scheme.Modules.pushforward u).obj
      (sheafTensor ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N)) :=
  (sheafTensorHomEquiv M N _).symm (tensorPullbackPresheafUnit u M N)

private theorem tensorPullbackUnit_section (W : X.Opens) (x : Γ(M, W)) (y : Γ(N, W)) :
    (tensorPullbackUnit u M N).app W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y)) =
      sheafTensorSection ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N) (u ⁻¹ᵁ W)
        (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)] serrePullbackSection u N W y) := by
  rw [sheafTensorSection_post]
  unfold tensorPullbackUnit
  rw [Equiv.apply_symm_apply]
  rfl

/-- The actual comparison from pullback of a tensor sheaf to the tensor of
the genuine pullbacks, obtained by the pullback adjunction. -/
private def pullbackTensorComparison : (Scheme.Modules.pullback u).obj (sheafTensor M N) ⟶
    sheafTensor ((Scheme.Modules.pullback u).obj M) ((Scheme.Modules.pullback u).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv _ _).symm
    (tensorPullbackUnit u M N)

/-- The comparison has exactly the original adjunction-unit normalization. -/
private theorem pullbackTensorComparison_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction u).unit.app (sheafTensor M N) ≫
      (Scheme.Modules.pushforward u).map (pullbackTensorComparison u M N) =
      tensorPullbackUnit u M N :=
  ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv _ _).apply_symm_apply _

private theorem pullbackTensorComparison_section (W : X.Opens) (x : Γ(M, W)) (y : Γ(N, W)) :
    (pullbackTensorComparison u M N).app (u ⁻¹ᵁ W)
      (serrePullbackSection u (sheafTensor M N) W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y))) =
      sheafTensorSection ((Scheme.Modules.pullback u).obj M)
        ((Scheme.Modules.pullback u).obj N) (u ⁻¹ᵁ W)
        (serrePullbackSection u M W x ⊗ₜ[Γ(P, u ⁻¹ᵁ W)] serrePullbackSection u N W y) := by
  have he := congrArg (fun k => k.app W (sheafTensorSection M N W (x ⊗ₜ[Γ(X, W)] y)))
    (pullbackTensorComparison_unit u M N)
  exact he.trans (tensorPullbackUnit_section u M N W x y)

end TensorPullback
end TensorPullbackImplementation

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules)

/-- Actual tensor unit on the original surface, constructed from the two
literal pullback units and module sheafification. -/
def arithmeticCartierTensorPullbackUnit : sheafTensor L M ⟶
    (Scheme.Modules.pushforward E.ι).obj
      (sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M)) :=
  TensorPullbackImplementation.tensorPullbackUnit E.ι L M

/-- Intrinsic comparison for the actual original E. No chart/frame/map
comparison or inverse is supplied by the caller. -/
def arithmeticCartierTensorComparison :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ⟶
      sheafTensor ((Scheme.Modules.pullback E.ι).obj L) ((Scheme.Modules.pullback E.ι).obj M) :=
  TensorPullbackImplementation.pullbackTensorComparison E.ι L M

/-- The original pullback adjunction unit determines the SAME comparison. -/
theorem arithmeticCartierTensorComparison_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app (sheafTensor L M) ≫
      (Scheme.Modules.pushforward E.ι).map (arithmeticCartierTensorComparison C E L M) =
      arithmeticCartierTensorPullbackUnit C E L M :=
  TensorPullbackImplementation.pullbackTensorComparison_unit E.ι L M

/-- Exact intrinsic normalization on actual pulled-back original sections. -/
theorem arithmeticCartierTensorComparison_section (W : C.X.Opens)
    (x : Γ(L, W)) (y : Γ(M, W)) :
    (arithmeticCartierTensorComparison C E L M).app (E.ι ⁻¹ᵁ W)
      (serrePullbackSection E.ι (sheafTensor L M) W
        (sheafTensorSection L M W (x ⊗ₜ[Γ(C.X, W)] y))) =
      sheafTensorSection ((Scheme.Modules.pullback E.ι).obj L)
        ((Scheme.Modules.pullback E.ι).obj M) (E.ι ⁻¹ᵁ W)
        (serrePullbackSection E.ι L W x ⊗ₜ[Γ(E.D, E.ι ⁻¹ᵁ W)]
          serrePullbackSection E.ι M W y) :=
  TensorPullbackImplementation.pullbackTensorComparison_section E.ι L M W x y

end ArithCoh.Deligne
