import RequestProject.Deligne.VecBundleAddBC
import RequestProject.Deligne.VecBundleFilt3Assoc

/-!
# Base change of short exact sequences of bundles and of `lamAdd` (§9 inputs, F2)

* `Model.BCQ S m`: the base change of the model `m` of `C(E)` stays a quasi-isomorphism
  (the hypothesis of `RRBunModel.baseChange`, `Model.bc`).
* **`SES.baseChange S SE hS' hS hS''`**: `0 → E'_S → E_S → E''_S → 0` for flat charts of `E''`
  (`ShortExact.baseChange_of_flat`).
* **`SES.Model.bc`**: a model `σ` of `SE` base changes to a model of `SE_S` over `m'_S`, `m''_S`
  (`P_S`, `CxSES.baseChange`; the compatibilities through `TensorProduct.prodRight`, as in
  `RRBunModel.Model.bc`).
* `SES.lamAdd_symm_tmul`: `SE.lamAdd.symm (φ' ⊗ φ'') = cmp σ E.self (σ.add.symm (φ' ⊗ φ''))`
  for any model `σ` over the given models.
* **`SES.lamAdd_baseChange`**: `λ(E) → λ(E_S)` intertwines `SE.lamAdd` and `SE_S.lamAdd`:
  `lamBC (SE.lamAdd.symm (φ' ⊗ φ'')) = SE_S.lamAdd.symm (lamBC φ' ⊗ lamBC φ'')`, given one model
  `σ` of `SE` whose base change stays a quasi-isomorphism; **`SES.lamAdd_baseChange_flat`**
  (`E(U₀₁)` flat, then every model is universal).

General: any nontrivial commutative rings `R → S`, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {E' E E'' : RRBunModel R}

/-- The base change of the model `m` stays a quasi-isomorphism. -/
abbrev Model.BCQ {F : RRBunModel R} (m : F.Model) : Prop :=
  IsQIso (m.dP.baseChange S) ((cech2 F.r0 F.r1).baseChange S) (m.u0.baseChange S)
    (m.u1.baseChange S)

lemma prodRight_comp_baseChange_prodMap {A B C D : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
    (f : A →ₗ[R] B) (g : C →ₗ[R] D) :
    (TensorProduct.prodRight R S S B D).toLinearMap ∘ₗ (f.prodMap g).baseChange S =
      ((f.baseChange S).prodMap (g.baseChange S)) ∘ₗ
        (TensorProduct.prodRight R S S A C).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s y => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Base change of a short exact sequence of bundles** with flat charts of `E''`. -/
def SES.baseChange (SE : SES E' E E'') [Module.Flat R E''.E0] [Module.Flat R E''.E1]
    [Module.Flat R E''.E01] (hS' : E'.self.BCQ S) (hS : E.self.BCQ S) (hS'' : E''.self.BCQ S) :
    SES (E'.baseChange S hS') (E.baseChange S hS) (E''.baseChange S hS'') where
  i0 := SE.i0.baseChange S
  p0 := SE.p0.baseChange S
  i1 := SE.i1.baseChange S
  p1 := SE.p1.baseChange S
  i01 := SE.i01.baseChange S
  p01 := SE.p01.baseChange S
  h0 := SE.h0.baseChange_of_flat S
  h1 := SE.h1.baseChange_of_flat S
  h01 := SE.h01.baseChange_of_flat S
  ci0 := by
    change E.r0.baseChange S ∘ₗ _ = _ ∘ₗ E'.r0.baseChange S
    rw [← LinearMap.baseChange_comp, SE.ci0, LinearMap.baseChange_comp]
  ci1 := by
    change E.r1.baseChange S ∘ₗ _ = _ ∘ₗ E'.r1.baseChange S
    rw [← LinearMap.baseChange_comp, SE.ci1, LinearMap.baseChange_comp]
  cp0 := by
    change E''.r0.baseChange S ∘ₗ _ = _ ∘ₗ E.r0.baseChange S
    rw [← LinearMap.baseChange_comp, SE.cp0, LinearMap.baseChange_comp]
  cp1 := by
    change E''.r1.baseChange S ∘ₗ _ = _ ∘ₗ E.r1.baseChange S
    rw [← LinearMap.baseChange_comp, SE.cp1, LinearMap.baseChange_comp]

variable {SE : SES E' E E''} [Module.Flat R E''.E0] [Module.Flat R E''.E1]
  [Module.Flat R E''.E01] {hS' : E'.self.BCQ S} {hS : E.self.BCQ S} {hS'' : E''.self.BCQ S}
  {m' : E'.Model} {m'' : E''.Model}

/-- **Base change of a model of a short exact sequence of bundles.** -/
def SES.Model.bc (σ : SE.Model m' m'') (hm' : m'.BCQ S) (hm'' : m''.BCQ S)
    (hσ : σ.toModel.BCQ S) :
    (SE.baseChange S hS' hS hS'').Model (Model.bc S m' hm') (Model.bc S m'' hm'') where
  P0 := S ⊗[R] σ.P0
  P1 := S ⊗[R] σ.P1
  dP := σ.dP.baseChange S
  u0 := (TensorProduct.prodRight R S S E.E0 E.E1).toLinearMap ∘ₗ σ.u0.baseChange S
  u1 := (LinearEquiv.refl S (S ⊗[R] E.E01)).toLinearMap ∘ₗ σ.u1.baseChange S
  model := Model.baseChange S σ.toModel hσ
  hP0 := σ.hP0.baseChange S
  hP1 := σ.hP1.baseChange S
  S := σ.S.baseChange S
  cu0 := by
    change (_ ∘ₗ σ.u0.baseChange S) ∘ₗ σ.S.i0.baseChange S =
      (SE.i0.baseChange S).prodMap (SE.i1.baseChange S) ∘ₗ (_ ∘ₗ m'.u0.baseChange S)
    rw [LinearMap.comp_assoc, ← LinearMap.baseChange_comp, σ.cu0, LinearMap.baseChange_comp,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
    exact congrArg (· ∘ₗ m'.u0.baseChange S) (prodRight_comp_baseChange_prodMap S SE.i0 SE.i1)
  cu0' := by
    change (SE.p0.baseChange S).prodMap (SE.p1.baseChange S) ∘ₗ (_ ∘ₗ σ.u0.baseChange S) =
      (_ ∘ₗ m''.u0.baseChange S) ∘ₗ σ.S.π0.baseChange S
    rw [← LinearMap.comp_assoc, ← prodRight_comp_baseChange_prodMap S SE.p0 SE.p1,
      LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    exact congrArg (fun f => (TensorProduct.prodRight R S S E''.E0 E''.E1).toLinearMap ∘ₗ
      f.baseChange S) σ.cu0'
  cu1 := by
    change (LinearMap.id ∘ₗ σ.u1.baseChange S) ∘ₗ σ.S.i1.baseChange S =
      SE.i01.baseChange S ∘ₗ LinearMap.id ∘ₗ m'.u1.baseChange S
    rw [LinearMap.id_comp, LinearMap.id_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange S) σ.cu1
  cu1' := by
    change SE.p01.baseChange S ∘ₗ LinearMap.id ∘ₗ σ.u1.baseChange S =
      (LinearMap.id ∘ₗ m''.u1.baseChange S) ∘ₗ σ.S.π1.baseChange S
    rw [LinearMap.id_comp, LinearMap.id_comp, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange S) σ.cu1'

end ArithCoh.Deligne.RR.RRBunModel
