module

public import RequestProject.Mumford.CurveTensorFunctor

/-!
# Actual homotopy transport on the signed tensor eigenspaces

The kernels of a commuting cochain endomorphism form actual subcomplexes.
When the endomorphisms are involutions and two is invertible, averaging an
actual homotopy with its conjugate makes it equivariant. Restricting this
homotopy transports genuine finite-model homotopy equivalences through the
plus and minus tensor subcomplexes. No geometric Künneth comparison is assumed.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.Mumford.CurveTensorInvariantHomotopy

open InvolutionSplit CurveTensorComplex

universe u
variable {R : Type u} [CommRing R]

section LinearKernels

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The chosen actual kernel; `false` is the plus kernel and `true` the minus kernel. -/
def kernelSubmodule (negative : Bool) (τ : M →ₗ[R] M) : Submodule R M :=
  if negative then minusSubmodule τ else plusSubmodule τ

/-- Restriction to the chosen actual eigenspace. -/
def kernelMap (negative : Bool) (τ : M →ₗ[R] M) (σ : N →ₗ[R] N)
    (f : M →ₗ[R] N) (hf : f.comp τ = σ.comp f) :
    kernelSubmodule negative τ →ₗ[R] kernelSubmodule negative σ :=
  f.restrict (fun x hx => by
    have he : f (τ x) = σ (f x) := LinearMap.congr_fun hf x
    cases negative
    · change x ∈ plusSubmodule τ at hx
      change f x ∈ plusSubmodule σ
      rw [mem_plusSubmodule] at hx ⊢
      rw [← he, hx]
    · change x ∈ minusSubmodule τ at hx
      change f x ∈ minusSubmodule σ
      rw [mem_minusSubmodule] at hx ⊢
      rw [← he, hx, map_neg])

@[simp] theorem kernelMap_coe (negative : Bool) (τ : M →ₗ[R] M) (σ : N →ₗ[R] N)
    (f : M →ₗ[R] N) (hf : f.comp τ = σ.comp f) (x : kernelSubmodule negative τ) :
    (kernelMap negative τ σ f hf x : N) = f x := rfl

end LinearKernels

section KernelCochain

variable {C D E : CochainComplex (ModuleCat.{u} R) ℕ}

def kernelObjects (negative : Bool) (τ : C ⟶ C) (q : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (kernelSubmodule negative (τ.f q).hom)

def kernelDifferential (negative : Bool) (τ : C ⟶ C) (q : ℕ) :
    kernelObjects negative τ q ⟶ kernelObjects negative τ (q + 1) :=
  ModuleCat.ofHom (kernelMap negative (τ.f q).hom (τ.f (q + 1)).hom
    (C.d q (q + 1)).hom (congrArg ModuleCat.Hom.hom (τ.comm q (q + 1))))

/-- Actual plus or minus kernels with the restricted actual differentials. -/
def kernelCochain (negative : Bool) (τ : C ⟶ C) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of _ (kernelDifferential negative τ) (fun q => by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change kernelSubmodule negative (τ.f q).hom at x
    apply Subtype.ext
    change (C.d (q + 1) (q + 2)).hom ((C.d q (q + 1)).hom x) = 0
    exact congrArg (fun k => k.hom x) (C.d_comp_d q (q + 1) (q + 2)))

@[simp] theorem kernelCochain_d (negative : Bool) (τ : C ⟶ C) (q : ℕ) :
    (kernelCochain negative τ).d q (q + 1) = kernelDifferential negative τ q := by
  simp [kernelCochain, CochainComplex.of]

/-- A genuinely commuting cochain map restricts to the actual kernels. -/
def kernelCochainMap (negative : Bool) (τ : C ⟶ C) (σ : D ⟶ D)
    (f : C ⟶ D) (hf : f ≫ σ = τ ≫ f) :
    kernelCochain negative τ ⟶ kernelCochain negative σ where
  f q := ModuleCat.ofHom (kernelMap negative (τ.f q).hom (σ.f q).hom (f.f q).hom
    ((congrArg ModuleCat.Hom.hom (congrArg (fun k => k.f q) hf)).symm))
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    rw [kernelCochain_d, kernelCochain_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change kernelSubmodule negative (τ.f i).hom at x
    apply Subtype.ext
    change (D.d i (i + 1)).hom ((f.f i).hom x) =
      (f.f (i + 1)).hom ((C.d i (i + 1)).hom x)
    exact congrArg (fun k => k.hom x) (f.comm i (i + 1))

@[simp] theorem kernelCochainMap_coe (negative : Bool) (τ : C ⟶ C) (σ : D ⟶ D)
    (f : C ⟶ D) (hf : f ≫ σ = τ ≫ f) (q : ℕ)
    (x : kernelSubmodule negative (τ.f q).hom) :
    (((kernelCochainMap negative τ σ f hf).f q).hom x :
      kernelSubmodule negative (σ.f q).hom).val = (f.f q).hom x :=
  rfl

@[simp] theorem kernelCochainMap_id (negative : Bool) (τ : C ⟶ C) :
    kernelCochainMap negative τ τ (𝟙 C) (by simp) = 𝟙 (kernelCochain negative τ) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

theorem commuting_comp (τ : C ⟶ C) (σ : D ⟶ D) (υ : E ⟶ E)
    (f : C ⟶ D) (g : D ⟶ E) (hf : f ≫ σ = τ ≫ f) (hg : g ≫ υ = σ ≫ g) :
    (f ≫ g) ≫ υ = τ ≫ (f ≫ g) := by
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

@[simp] theorem kernelCochainMap_comp (negative : Bool)
    (τ : C ⟶ C) (σ : D ⟶ D) (υ : E ⟶ E)
    (f : C ⟶ D) (g : D ⟶ E) (hf : f ≫ σ = τ ≫ f) (hg : g ≫ υ = σ ≫ g) :
    kernelCochainMap negative τ υ (f ≫ g) (commuting_comp τ σ υ f g hf hg) =
      kernelCochainMap negative τ σ f hf ≫ kernelCochainMap negative σ υ g hg := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rfl

section Average

variable [Invertible (2 : R)]

theorem half_double {A : Type*} [AddCommGroup A] [Module R A] (a : A) :
    (⅟2 : R) • (a + a) = a := by
  rw [← two_smul R a, smul_smul, invOf_mul_self, one_smul]

/-- Conjugating the actual homotopy by the actual involutions preserves its endpoints. -/
def conjugateHomotopy (τ : C ⟶ C) (σ : D ⟶ D) (hσ : σ ≫ σ = 𝟙 D)
    {f g : C ⟶ D} (hf : f ≫ σ = τ ≫ f) (hg : g ≫ σ = τ ≫ g) (H : Homotopy f g) :
    Homotopy f g where
  hom i j := (τ.f i ≫ H.hom i j) ≫ σ.f j
  zero i j hij := by rw [H.zero i j hij, comp_zero, zero_comp]
  comm i := by
    have hF : (τ ≫ f) ≫ σ = f := by rw [← hf, Category.assoc, hσ, comp_id]
    have hG : (τ ≫ g) ≫ σ = g := by rw [← hg, Category.assoc, hσ, comp_id]
    simpa only [Homotopy.compLeft, Homotopy.compRight, hF, hG]
      using ((H.compLeft τ).compRight σ).comm i

/-- The averaged actual homotopy retains an explicit component formula. -/
def averageHomotopy (τ : C ⟶ C) (σ : D ⟶ D) (hσ : σ ≫ σ = 𝟙 D)
    {f g : C ⟶ D} (hf : f ≫ σ = τ ≫ f) (hg : g ≫ σ = τ ≫ g) (H : Homotopy f g) :
    Homotopy f g where
  hom i j := (⅟2 : R) • (H.hom i j + (τ.f i ≫ H.hom i j) ≫ σ.f j)
  zero i j hij := by rw [H.zero i j hij, comp_zero, zero_comp, add_zero, smul_zero]
  comm i := by
    simpa only [Homotopy.add, Homotopy.smul, conjugateHomotopy, half_double]
      using ((H.add (conjugateHomotopy τ σ hσ hf hg H)).smul (⅟2 : R)).comm i

/-- Averaging intertwines the two involutions component by component. -/
theorem averageHomotopy_comm (τ : C ⟶ C) (σ : D ⟶ D)
    (hτ : τ ≫ τ = 𝟙 C) (hσ : σ ≫ σ = 𝟙 D)
    {f g : C ⟶ D} (hf : f ≫ σ = τ ≫ f) (hg : g ≫ σ = τ ≫ g)
    (H : Homotopy f g) (i j : ℕ) :
    τ.f i ≫ (averageHomotopy τ σ hσ hf hg H).hom i j =
      (averageHomotopy τ σ hσ hf hg H).hom i j ≫ σ.f j := by
  have ht : τ.f i ≫ τ.f i = 𝟙 (C.X i) := congrArg (fun k => k.f i) hτ
  have hs : σ.f j ≫ σ.f j = 𝟙 (D.X j) := congrArg (fun k => k.f j) hσ
  change τ.f i ≫ ((⅟2 : R) • (H.hom i j + (τ.f i ≫ H.hom i j) ≫ σ.f j)) =
    ((⅟2 : R) • (H.hom i j + (τ.f i ≫ H.hom i j) ≫ σ.f j)) ≫ σ.f j
  rw [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp]
  congr 1
  calc
    _ = τ.f i ≫ H.hom i j + H.hom i j ≫ σ.f j := by
      rw [Category.assoc (τ.f i) (H.hom i j) (σ.f j),
        ← Category.assoc (τ.f i) (τ.f i) (H.hom i j ≫ σ.f j), ht, id_comp]
    _ = H.hom i j ≫ σ.f j + τ.f i ≫ H.hom i j := add_comm _ _
    _ = _ := by rw [Category.assoc (τ.f i ≫ H.hom i j) (σ.f j) (σ.f j), hs, comp_id]

end Average

/-- An actual equivariant homotopy restricts to either actual kernel subcomplex. -/
def kernelCochainHomotopy (negative : Bool) (τ : C ⟶ C) (σ : D ⟶ D)
    {f g : C ⟶ D} (hf : f ≫ σ = τ ≫ f) (hg : g ≫ σ = τ ≫ g) (H : Homotopy f g)
    (hH : ∀ i j, τ.f i ≫ H.hom i j = H.hom i j ≫ σ.f j) :
    Homotopy (kernelCochainMap negative τ σ f hf) (kernelCochainMap negative τ σ g hg) where
  hom i j := ModuleCat.ofHom (kernelMap negative (τ.f i).hom (σ.f j).hom
    (H.hom i j).hom (congrArg ModuleCat.Hom.hom (hH i j)))
  zero i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change kernelSubmodule negative (τ.f i).hom at x
    apply Subtype.ext
    change (H.hom i j).hom x = 0
    rw [H.zero i j hij]
    rfl
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero _ 0 (by simp), add_zero, kernelCochain_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change kernelSubmodule negative (τ.f 0).hom at x
      apply Subtype.ext
      change (f.f 0).hom x = (H.hom 1 0).hom ((C.d 0 1).hom x) + (g.f 0).hom x
      have hc := H.comm 0
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl),
        prevD_eq_zero _ 0 (by simp), add_zero] at hc
      exact congrArg (fun k => k.hom x) hc
    | succ i =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (i + 1) (i + 2) from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl),
        kernelCochain_d, kernelCochain_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change kernelSubmodule negative (τ.f (i + 1)).hom at x
      apply Subtype.ext
      change (f.f (i + 1)).hom x =
        (H.hom (i + 2) (i + 1)).hom ((C.d (i + 1) (i + 2)).hom x) +
          (D.d i (i + 1)).hom ((H.hom (i + 1) i).hom x) + (g.f (i + 1)).hom x
      have hc := H.comm (i + 1)
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (i + 1) (i + 2) from rfl),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)] at hc
      exact congrArg (fun k => k.hom x) hc

/-- Averaging and restriction give a real homotopy equivalence on the actual eigenspaces. -/
def kernelCochainHomotopyEquiv [Invertible (2 : R)] (negative : Bool)
    (τ : C ⟶ C) (σ : D ⟶ D) (hτ : τ ≫ τ = 𝟙 C) (hσ : σ ≫ σ = 𝟙 D)
    (e : HomotopyEquiv C D) (hf : e.hom ≫ σ = τ ≫ e.hom)
    (hi : e.inv ≫ τ = σ ≫ e.inv) :
    HomotopyEquiv (kernelCochain negative τ) (kernelCochain negative σ) where
  hom := kernelCochainMap negative τ σ e.hom hf
  inv := kernelCochainMap negative σ τ e.inv hi
  homotopyHomInvId := by
    have hc := commuting_comp τ σ τ e.hom e.inv hf hi
    have hId : (𝟙 C) ≫ τ = τ ≫ (𝟙 C) := by simp
    have Hk := kernelCochainHomotopy negative τ τ hc hId
      (averageHomotopy τ τ hτ hc hId e.homotopyHomInvId)
      (averageHomotopy_comm τ τ hτ hτ hc hId e.homotopyHomInvId)
    simpa only [kernelCochainMap_comp negative τ σ τ e.hom e.inv hf hi,
      kernelCochainMap_id] using Hk
  homotopyInvHomId := by
    have hc := commuting_comp σ τ σ e.inv e.hom hi hf
    have hId : (𝟙 D) ≫ σ = σ ≫ (𝟙 D) := by simp
    have Hk := kernelCochainHomotopy negative σ σ hc hId
      (averageHomotopy σ σ hσ hc hId e.homotopyInvHomId)
      (averageHomotopy_comm σ σ hσ hσ hc hId e.homotopyInvHomId)
    simpa only [kernelCochainMap_comp negative σ τ σ e.inv e.hom hi hf,
      kernelCochainMap_id] using Hk

end KernelCochain

section TensorSpecialization

variable [Invertible (2 : R)]
  {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The actual invariant tensor subcomplex of the finite two-term model. -/
abbrev plusTensorCochain (d : P0 →ₗ[R] P1) :=
  kernelCochain false (tensorSquareCochainSwap d)

/-- The actual anti-invariant tensor subcomplex of the finite two-term model. -/
abbrev minusTensorCochain (d : P0 →ₗ[R] P1) :=
  kernelCochain true (tensorSquareCochainSwap d)

/-- Actual plus-kernel finite-model transport from an actual two-term homotopy equivalence. -/
def plusTensorHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    HomotopyEquiv (plusTensorCochain dP) (plusTensorCochain dQ) :=
  kernelCochainHomotopyEquiv false (tensorSquareCochainSwap dP) (tensorSquareCochainSwap dQ)
    (tensorSquareCochainSwap_squared dP) (tensorSquareCochainSwap_squared dQ)
    (tensorSquareCochainHomotopyEquiv e)
    (tensorSquareCochainMap_swap e.hom) (tensorSquareCochainMap_swap e.inv)

/-- Actual minus-kernel finite-model transport from the same concrete comparison. -/
def minusTensorHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    HomotopyEquiv (minusTensorCochain dP) (minusTensorCochain dQ) :=
  kernelCochainHomotopyEquiv true (tensorSquareCochainSwap dP) (tensorSquareCochainSwap dQ)
    (tensorSquareCochainSwap_squared dP) (tensorSquareCochainSwap_squared dQ)
    (tensorSquareCochainHomotopyEquiv e)
    (tensorSquareCochainMap_swap e.hom) (tensorSquareCochainMap_swap e.inv)

end TensorSpecialization

end ArithCoh.Mumford.CurveTensorInvariantHomotopy
