module

public import RequestProject.Projective.QcohAffineH1
public import RequestProject.PNCohomology.SheafStandardSystemCore
public import RequestProject.PNCohomology.CechSystemExactnessCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

variable {X : Scheme.{u}}

lemma basicOpen_mul_prod {U : X.Opens} {κ : Type*} [DecidableEq κ] (g : Γ(X, U))
    (f : κ → Γ(X, U)) (I : Finset κ) :
    X.basicOpen (g * ∏ i ∈ I, f i) = X.basicOpen g ⊓ I.inf (fun k => X.basicOpen (f k)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [prod_insert ha, inf_insert, show g * (f a * ∏ i ∈ I, f i) = f a * (g * ∏ i ∈ I, f i) by ring,
      Scheme.basicOpen_mul, ih, inf_left_comm]

lemma resL_refl (L : X.Modules) {W : X.Opens} (h : W ≤ W) (s : Γ(L, W)) : resL L h s = s := by
  simp only [resL]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, L.presheaf.map_id]
  rfl

/-- **Basic Čech-acyclicity.**  On every basic open `D(g) ⊆ U` and every finite cover of it by basic
opens `D(f_k)` of `U`, the Čech complex of `G` is exact in all positive degrees. -/
def BasicAcyclic (U : X.Opens) (G : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}) :
    Prop :=
  ∀ (g : Γ(X, U)) (κ : Type u) [Fintype κ] [LinearOrder κ] (f : κ → Γ(X, U)),
    (∀ k, X.basicOpen (f k) ≤ X.basicOpen g) → X.basicOpen g ≤ ⨆ k, X.basicOpen (f k) →
    ∀ p, 1 ≤ p → (sys G (stdSys (X := X.toTopCat) (X.basicOpen g)
      (fun k => X.basicOpen (f k)))).ExactAt p

/-! ### Step 2: localizing modules are basic-acyclic -/

/-- Sections of an `𝒪_X`-module over `V ⊓ ⋂ W_i`, as a `Γ(X, V)`-module. -/
def modSysModule (L : X.Modules) (V : X.Opens) {κ : Type*} [LinearOrder κ] (W : κ → X.Opens)
    (I : Finset κ) : Module Γ(X, V) Γ(L, (stdSys (X := X.toTopCat) V W).O I) :=
  Module.compHom _ (resO (stdSys_le_left (X := X.toTopCat) V W I))

attribute [local instance] modSysModule

/-- The Čech system of an `𝒪_X`-module on `stdSys`, as a system of `Γ(X, V)`-modules. -/
abbrev modSys (L : X.Modules) (V : X.Opens) {κ : Type*} [LinearOrder κ] (W : κ → X.Opens) :
    System κ Γ(X, V) where
  M I := Γ(L, (stdSys (X := X.toTopCat) V W).O I)
  ρ := fun {I J} h =>
    { toFun := resL L ((stdSys (X := X.toTopCat) V W).anti h)
      map_add' := map_add _
      map_smul' := fun a x => by
        have h1 := resL_smul L ((stdSys (X := X.toTopCat) V W).anti h)
          (resO (stdSys_le_left (X := X.toTopCat) V W I) a) x
        rw [resO_resO] at h1
        exact h1 }
  ρ_id _ x := resL_refl L _ x
  ρ_comp _ _ x := resL_resL L _ _ x

end ArithCoh.AffineAcyclic
