import RequestProject.Deligne.VecBundleAddIndep
import RequestProject.Deligne.VecBundleAssoc

/-!
# Filtrations: `λ(E) ≅ ⊗ λ(Lᵢ)` and associativity of the steps (§9 inputs, B7b)

* **`RRBunModel.Filt E Ls`**: a filtration `0 ⊂ E₁ ⊂ … ⊂ Eₖ = E` with successive quotients
  `Ls = [Lₖ, …, L₁]` (`base L`: `E₁ = L₁`; `step SE F`: `0 → E' → E → L → 0` on top of a
  filtration of `E'`). Line-bundle quotients are the case `rk Lᵢ = 1`.
* **`Filt.lam`**: `λ(E) ≃ (…(R ⊗ λL₁) ⊗ …) ⊗ λLₖ` (`lamList`), the iterate of `SES.lamAdd`
  along the steps (so it agrees with (11.1.3) at every step by construction, `Filt.lam_step`).
* **`ModelFilt3`**: a filtration `E₁ ⊂ E₂ ⊂ E₃` with `F = E₃/E₁`, `0 → L₂ → F → L₃ → 0`, on
  models: models `σ₁₂` (of `E₁ ⊂ E₂`), `σF` (of `L₂ ⊂ F`), a model `M` of `E₃`, and a filtration
  of complexes `CxFilt3` of the models lying over the bundle sequences.
  **`ModelFilt3.assoc`**: the two isomorphisms `λ(E₃) ≃ λ(E₁) ⊗ λ(L₂) ⊗ λ(L₃)` through `E₂` and
  through `F` agree (up to `TensorProduct.assoc` and the identification of degrees `castCx`):
  Deligne 4.3(d) for (11.1.3), from `detSESK_assoc`.

General. Open: the existence of a `ModelFilt3` for every three-step filtration of bundles
(compatible horseshoe models for the `3 × 3` diagram), and hence bundle-level associativity
for `lamAdd` on the given models; with it, `Filt.lam` is independent of how steps are grouped.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R]

/-- `(…(R ⊗ λL₁) ⊗ …) ⊗ λLₖ` for `Ls = [Lₖ, …, L₁]` (as an `R`-module). -/
def lamList : List (RRBunModel R) → ModuleCat.{u} R
  | [] => ModuleCat.of R R
  | L :: Ls => ModuleCat.of R (lamList Ls ⊗[R] L.lam)

/-- **A filtration of `E` with successive quotients `Ls`** (top quotient first). -/
inductive Filt : RRBunModel R → List (RRBunModel R) → Type (u + 1)
  | base (L : RRBunModel R) : Filt L [L]
  | step {E' E L : RRBunModel R} {Ls : List (RRBunModel R)} (SE : SES E' E L) (F : Filt E' Ls) :
      Filt E (L :: Ls)

variable [Nontrivial R]

/-- **`λ(E) ≃ ⊗ λ(Lᵢ)`** along a filtration: the iterate of `SES.lamAdd`. -/
def Filt.lam : {E : RRBunModel R} → {Ls : List (RRBunModel R)} → Filt E Ls →
    (E.lam ≃ₗ[R] (lamList Ls : Type u))
  | _, _, .base L =>
      (TensorProduct.lid R L.lam).symm
  | _, _, .step SE F => SE.lamAdd.trans (TensorProduct.congr F.lam (LinearEquiv.refl R _))

/-- Each step of `Filt.lam` is (11.1.3). -/
theorem Filt.lam_step {E' E L : RRBunModel R} {Ls : List (RRBunModel R)} (SE : SES E' E L)
    (F : Filt E' Ls) :
    (Filt.step SE F).lam = SE.lamAdd.trans (TensorProduct.congr F.lam (LinearEquiv.refl R _)) :=
  rfl

/-! ### Associativity on models -/

variable {E1 E2 E3 L2 L3 F : RRBunModel R}

/-- **A three-step filtration on models**: `E₁ ⊂ E₂ ⊂ E₃` (`S12`, `S23`), `F = E₃/E₁` (`S13`),
`0 → L₂ → F → L₃ → 0` (`SF`), with models `σ12`, `σF` of the outer sequences, a model `P` of
`E₃`, and the sequences of models `BD : P(E₂) → P → P(L₃)`, `AD : P(E₁) → P → P(F)` making a
filtration of complexes over the bundle sequences. -/
structure ModelFilt3 (S12 : SES E1 E2 L2) (S23 : SES E2 E3 L3) (S13 : SES E1 E3 F)
    (SF : SES L2 F L3) (m1 : E1.Model) (n2 : L2.Model) (n3 : L3.Model) where
  σ12 : S12.Model m1 n2
  σF : SF.Model n2 n3
  P0 : Type u
  P1 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  [iP1 : AddCommGroup P1] [mP1 : Module R P1] [fP1 : Module.Finite R P1]
  [pP1 : Module.Projective R P1]
  dP : P0 →ₗ[R] P1
  u0 : P0 →ₗ[R] E3.E0 × E3.E1
  u1 : P1 →ₗ[R] E3.E01
  model : IsQIso dP (cech2 E3.r0 E3.r1) u0 u1
  hP0 : HasRank (R := R) P0 (m1.p0 + n2.p0 + n3.p0)
  hP1 : HasRank (R := R) P1 (m1.p1 + n2.p1 + n3.p1)
  BD : CxSES σ12.dP dP n3.dP
  AD : CxSES m1.dP dP σF.dP
  i0 : AD.i0 = BD.i0 ∘ₗ σ12.S.i0
  i1 : AD.i1 = BD.i1 ∘ₗ σ12.S.i1
  p0 : BD.π0 = σF.S.π0 ∘ₗ AD.π0
  p1 : BD.π1 = σF.S.π1 ∘ₗ AD.π1
  c0 : AD.π0 ∘ₗ BD.i0 = σF.S.i0 ∘ₗ σ12.S.π0
  c1 : AD.π1 ∘ₗ BD.i1 = σF.S.i1 ∘ₗ σ12.S.π1
  bu0 : u0 ∘ₗ BD.i0 = S23.cech.i0 ∘ₗ σ12.u0
  bu0' : S23.cech.π0 ∘ₗ u0 = n3.u0 ∘ₗ BD.π0
  bu1 : u1 ∘ₗ BD.i1 = S23.cech.i1 ∘ₗ σ12.u1
  bu1' : S23.cech.π1 ∘ₗ u1 = n3.u1 ∘ₗ BD.π1
  au0 : u0 ∘ₗ AD.i0 = S13.cech.i0 ∘ₗ m1.u0
  au0' : S13.cech.π0 ∘ₗ u0 = σF.u0 ∘ₗ AD.π0
  au1 : u1 ∘ₗ AD.i1 = S13.cech.i1 ∘ₗ m1.u1
  au1' : S13.cech.π1 ∘ₗ u1 = σF.u1 ∘ₗ AD.π1

attribute [instance] ModelFilt3.iP0 ModelFilt3.mP0 ModelFilt3.fP0 ModelFilt3.pP0
  ModelFilt3.iP1 ModelFilt3.mP1 ModelFilt3.fP1 ModelFilt3.pP1

namespace ModelFilt3

variable {S12 : SES E1 E2 L2} {S23 : SES E2 E3 L3} {S13 : SES E1 E3 F} {SF : SES L2 F L3}
  {m1 : E1.Model} {n2 : L2.Model} {n3 : L3.Model} (X : ModelFilt3 S12 S23 S13 SF m1 n2 n3)

/-- The model of `E₂ ⊂ E₃` (over `σ12`, `n3`). -/
def σ23 : S23.Model X.σ12.toModel n3 :=
  { P0 := X.P0, P1 := X.P1, dP := X.dP, u0 := X.u0, u1 := X.u1, model := X.model,
    hP0 := X.hP0, hP1 := X.hP1, S := X.BD, cu0 := X.bu0, cu0' := X.bu0', cu1 := X.bu1,
    cu1' := X.bu1' }

/-- The model of `E₁ ⊂ E₃` (over `m1`, `σF`). -/
def σ13 : S13.Model m1 X.σF.toModel :=
  { P0 := X.P0, P1 := X.P1, dP := X.dP, u0 := X.u0, u1 := X.u1, model := X.model,
    hP0 := fun p => (X.hP0 p).trans (Nat.add_assoc _ _ _),
    hP1 := fun p => (X.hP1 p).trans (Nat.add_assoc _ _ _),
    S := X.AD, cu0 := X.au0, cu0' := X.au0', cu1 := X.au1, cu1' := X.au1' }

/-- The filtration of complexes. -/
def cx : CxFilt3 m1.dP X.σ12.dP n2.dP X.dP n3.dP X.σF.dP :=
  ⟨X.σ12.S, X.BD, X.AD, X.σF.S, X.i0, X.i1, X.p0, X.p1, X.c0, X.c1⟩

/-- **Associativity of (11.1.3) along a three-step filtration** (Deligne 4.3(d)), on models:
going `λE₁ ⊗ λL₂ ⊗ λL₃ → λE₂ ⊗ λL₃ → λE₃` and then back through `F`
(`λE₃ → λE₁ ⊗ λF`, `λF → λL₂ ⊗ λL₃`) is `TensorProduct.assoc`. -/
theorem assoc_tmul (φa : m1.lam) (φc : n2.lam) (φe : n3.lam) :
    X.σ13.add ((castCx (D0 := X.P0) (D1 := X.P1) m1.p0 m1.p1 n2.p0 n2.p1 n3.p0 n3.p1).symm
        (X.σ23.add.symm (X.σ12.add.symm (φa ⊗ₜ φc) ⊗ₜ φe))) =
      φa ⊗ₜ X.σF.add.symm (φc ⊗ₜ φe) := by
  have h := detSESK_assoc X.cx m1.hP0 m1.hP1 n2.hP0 n2.hP1 n3.hP0 n3.hP1 X.σ12.hP0
    X.σ12.hP1 X.σF.hP0 X.σF.hP1 φa φc φe
  dsimp only [cx] at h
  change (detSESK X.AD m1.hP0 m1.hP1 X.σF.hP0 X.σF.hP1).symm
      ((castCx (D0 := X.P0) (D1 := X.P1) m1.p0 m1.p1 n2.p0 n2.p1 n3.p0 n3.p1).symm
        (detSESK X.BD X.σ12.hP0 X.σ12.hP1 n3.hP0 n3.hP1
          (detSESK X.σ12.S m1.hP0 m1.hP1 n2.hP0 n2.hP1 (φa ⊗ₜ φc) ⊗ₜ φe))) =
    φa ⊗ₜ detSESK X.σF.S n2.hP0 n2.hP1 n3.hP0 n3.hP1 (φc ⊗ₜ φe)
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end ModelFilt3

end ArithCoh.Deligne.RR.RRBunModel
