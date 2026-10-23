module

public import RequestProject.PNCohomology.LESFiniteness
public import RequestProject.PNCohomology.PNMain

/-!
# Iteration 3 (item 6): finite twist resolutions give finite cohomology

`TwistResolved R N` is the smallest class of `𝒪`-modules on `ℙᴺ_R` that

* contains every twisting sheaf `O(n) = PNTwist R N n`,
* is closed under isomorphism,
* is closed under extensions (if `0 → L₁ → L₂ → L₃ → 0` is exact with `L₁`, `L₃` in the class,
  then `L₂` is in it; in particular it is closed under finite direct sums), and
* is closed under cokernels of injections (if `0 → L₁ → L₂ → L₃ → 0` is exact with `L₁`, `L₂` in
  the class, then `L₃` is in it).

Every `𝒪`-module with a finite resolution `0 → E_m → ⋯ → E₀ → L → 0` by finite direct sums of
twists `O(n_k)` belongs to the class (split the resolution into short exact sequences and use
the cokernel step, starting from the left).  Exactness is exactness of the underlying abelian
sheaves.  The existence of such resolutions is **not** proved here: it stays an explicit
hypothesis (membership in the class).

Main result (`TwistResolved.finite_HR`): over a Noetherian ring `R`, every member `L` of the class
has finite `R`-modules `H^q(ℙᴺ_R, L)` for all `q` (Mathlib's derived-functor cohomology, with
the `R`-module structure of the structure morphism).  The proof uses the long exact sequence of
`Sheaf.H'` (`LESFiniteness.lean`) and the computation of `H^q(ℙᴺ_R, O(n))` (`PNMain.lean`).
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Projective ArithCoh.PN ArithCoh.Curves
  ArithCoh.SheafCoh

/-- A morphism of `𝒪_X`-modules commutes with the base-ring action. -/
lemma toSheaf_map_baseAct_comm {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))
    {L L' : X.Modules} (ψ : L ⟶ L') (r : R) :
    baseAct φ L r ≫ (SheafOfModules.toSheaf _).map ψ =
      (SheafOfModules.toSheaf _).map ψ ≫ baseAct φ L' r := by
  apply Sheaf.hom_ext; ext W s
  exact Scheme.Modules.Hom.app_smul ψ (baseSec φ W.unop r) s

/-- An isomorphism of `𝒪_X`-modules induces an `R`-linear equivalence on sheaf cohomology. -/
def HR_linearEquiv_of_iso {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))
    {L L' : X.Modules} (e : L ≅ L') (q : ℕ) : HR φ L q ≃ₗ[R] HR φ L' q :=
  LinearEquiv.ofLinear
    (H'mapR (baseAction φ L) (baseAction φ L') ((SheafOfModules.toSheaf _).map e.hom)
      (toSheaf_map_baseAct_comm φ e.hom) q ⊤)
    (H'mapR (baseAction φ L') (baseAction φ L) ((SheafOfModules.toSheaf _).map e.inv)
      (toSheaf_map_baseAct_comm φ e.inv) q ⊤)
    (by
      ext x
      change H'map _ q ⊤ (H'map _ q ⊤ x) = x
      rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, H'map_id])
    (by
      ext x
      change H'map _ q ⊤ (H'map _ q ⊤ x) = x
      rw [← H'map_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id, H'map_id])

variable (R : Type) [CommRing R] (N : ℕ)

/-- **The `𝒪`-modules on `ℙᴺ_R` built from twists by extensions and cokernels** (see the module
docstring).  Short exactness is that of the underlying abelian sheaves. -/
inductive TwistResolved : (space R N).Modules → Prop
  | twist (n : ℤ) : TwistResolved (PNTwist R N n)
  | of_iso {L L' : (space R N).Modules} (e : L ≅ L') : TwistResolved L → TwistResolved L'
  | extension {L₁ L₂ L₃ : (space R N).Modules} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃)
      (w : (SheafOfModules.toSheaf _).map f ≫ (SheafOfModules.toSheaf _).map g = 0)
      (hS : (ShortComplex.mk _ _ w).ShortExact) :
      TwistResolved L₁ → TwistResolved L₃ → TwistResolved L₂
  | cokernel {L₁ L₂ L₃ : (space R N).Modules} (f : L₁ ⟶ L₂) (g : L₂ ⟶ L₃)
      (w : (SheafOfModules.toSheaf _).map f ≫ (SheafOfModules.toSheaf _).map g = 0)
      (hS : (ShortComplex.mk _ _ w).ShortExact) :
      TwistResolved L₁ → TwistResolved L₂ → TwistResolved L₃

variable {R N}

/-- **Finite twist resolutions give finite cohomology.** Over a Noetherian ring `R` and for
`N > 0`, if the `𝒪`-module `L` on `ℙᴺ_R` is built from twists `O(n)` by extensions and cokernels
(`TwistResolved`), then every `H^q(ℙᴺ_R, L)` is a finite `R`-module. -/
theorem TwistResolved.finite_HR [IsNoetherianRing R] (hN : 0 < N) {L : (space R N).Modules}
    (h : TwistResolved R N L) (q : ℕ) : Module.Finite R (HR (pnBase R N) L q) := by
  induction h generalizing q with
  | twist n => exact pn_sheafHq_finite hN n q
  | of_iso e _ ih =>
    haveI := ih q
    exact Module.Finite.equiv (HR_linearEquiv_of_iso (pnBase R N) e q)
  | extension f g w hS _ _ ih₁ ih₃ =>
    exact finite_H_X₂_of_short_exact hS (baseAction (pnBase R N) _) (baseAction (pnBase R N) _)
      (baseAction (pnBase R N) _) (toSheaf_map_baseAct_comm _ f) (toSheaf_map_baseAct_comm _ g)
      ⊤ ih₁ ih₃ q
  | cokernel f g w hS _ _ ih₁ ih₂ =>
    exact finite_H_X₃_of_short_exact hS (baseAction (pnBase R N) _) (baseAction (pnBase R N) _)
      (baseAction (pnBase R N) _) (toSheaf_map_baseAct_comm _ f) (toSheaf_map_baseAct_comm _ g)
      ⊤ ih₁ ih₂ q

/-! ### Finite direct sums -/

section Biprod

open Limits

variable {X : Scheme.{u}}

lemma toSheaf_map_add {L L' : X.Modules} (f g : L ⟶ L') :
    (SheafOfModules.toSheaf _).map (f + g) =
      (SheafOfModules.toSheaf _).map f + (SheafOfModules.toSheaf _).map g := by
  apply Sheaf.hom_ext; ext W s; rfl

lemma toSheaf_map_zero (L L' : X.Modules) :
    (SheafOfModules.toSheaf _).map (0 : L ⟶ L') = 0 := by
  apply Sheaf.hom_ext; ext W s; rfl

lemma toSheaf_biprod_w (L₁ L₂ : X.Modules) :
    (SheafOfModules.toSheaf _).map (biprod.inl : L₁ ⟶ L₁ ⊞ L₂) ≫
      (SheafOfModules.toSheaf _).map biprod.snd = 0 := by
  rw [← CategoryTheory.Functor.map_comp, biprod.inl_snd, toSheaf_map_zero]

/-- The sequence `0 → L₁ → L₁ ⊞ L₂ → L₂ → 0` is split exact on underlying abelian sheaves. -/
def toSheaf_biprod_splitting (L₁ L₂ : X.Modules) :
    (ShortComplex.mk _ _ (toSheaf_biprod_w L₁ L₂)).Splitting where
  r := (SheafOfModules.toSheaf _).map biprod.fst
  s := (SheafOfModules.toSheaf _).map biprod.inr
  f_r := by
    dsimp; rw [← CategoryTheory.Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  s_g := by
    dsimp; rw [← CategoryTheory.Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  id := by
    dsimp
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← toSheaf_map_add,
      biprod.total, CategoryTheory.Functor.map_id]

/-- `TwistResolved` is closed under binary direct sums. -/
theorem TwistResolved.biprod {L₁ L₂ : (space R N).Modules} (h₁ : TwistResolved R N L₁)
    (h₂ : TwistResolved R N L₂) : TwistResolved R N (L₁ ⊞ L₂) :=
  .extension _ _ (toSheaf_biprod_w L₁ L₂) (toSheaf_biprod_splitting L₁ L₂).shortExact h₁ h₂

/-- **Example.** Over a Noetherian ring, `H^q(ℙᴺ_R, O(a) ⊕ O(b))` is a finite `R`-module. -/
theorem finite_HR_twist_biprod [IsNoetherianRing R] (hN : 0 < N) (a b : ℤ) (q : ℕ) :
    Module.Finite R (HR (pnBase R N) (PNTwist R N a ⊞ PNTwist R N b) q) :=
  ((TwistResolved.twist a).biprod (TwistResolved.twist b)).finite_HR hN q

end Biprod

end ArithCoh.PNCoh
