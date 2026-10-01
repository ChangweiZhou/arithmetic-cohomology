module

public import RequestProject.BaseLinear.SheafAction
public import RequestProject.Curves.Refinement

/-!
# Round 4D (II–III): the base-ring action for a scheme over `Spec R`

Let `X` be a scheme with a ring map `φ : R → Γ(X, 𝒪_X)`; for a morphism `f : X ⟶ Spec R` this
is `baseHom f` (`Γ(f)` composed with `Γ(Spec R) ≅ R`), and conversely every such `φ` comes from
the morphism `X ⟶ Spec Γ(X) ⟶ Spec R` (Γ–Spec adjunction).  For an `𝒪_X`-module `L`:

* `baseAction φ L : SheafRAction R (modAb L)`: `r` acts on `Γ(W, L)` by multiplication with
  `φ(r)|_W` (the `Γ(W, 𝒪_X)`-module structure of `L`), an actual endomorphism of the abelian sheaf
  underlying `L`.  This gives (`SheafAction.lean`) the canonical `R`-module structures on all
  `Γ(W, L)` (restriction `R`-linear, **B1**) and on Mathlib's sheaf cohomology
  `HR φ L j = H^j(X, L) = (modAb L).H' j ⊤`.
* `cechComplexR φ L 𝔘 : C⁰ →ₗ[R] Ž¹`: **the `R`-linear actual Čech complex (B5)**;
  `cechComplexR_restrictScalars : (cechComplexR φ L 𝔘).restrictScalars ℤ = cechComplex L 𝔘`
  **(B6)**, by `rfl`: the Round-4C complex is not duplicated.
* `cechComplexR_H0_sheaf`, `cechComplexR_H1_sheaf`: the Round-4C Čech-to-sheaf equivalences,
  upgraded to `R`-linear equivalences **(B3)**.
* `trivializedCechComplexR`, `frameC0R`, `frameC1R`, `frameChainIso`: the coordinate
  (trivialised line-bundle) Čech complex is `R`-linear and the frame identification with the
  actual Čech complex is an `R`-linear chain isomorphism; so are the frame-change maps
  (`frameChangeC0R`, `frameChangeC1R`).
* `cechRefineR`: the refinement chain map is `R`-linear, restricts to the Round-4C `cechRefine`,
  and is a quasi-isomorphism **(B4)**.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh

/-! ### Restriction of scalars for two-term complexes -/

section RestrictScalars

variable {R : Type*} [CommRing R] {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [AddCommGroup P1]
  [AddCommGroup Q0] [AddCommGroup Q1] [Module R P0] [Module R P1] [Module R Q0] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The underlying `ℤ`-linear chain map of an `R`-linear chain map. -/
def TwoTermHom.restrictZ (f : TwoTermHom dP dQ) :
    TwoTermHom (dP.restrictScalars ℤ) (dQ.restrictScalars ℤ) where
  f0 := f.f0.restrictScalars ℤ
  f1 := f.f1.restrictScalars ℤ
  comm := by
    ext x
    exact congrArg (fun g => g x) f.comm

/-- Being a quasi-isomorphism only depends on the underlying additive chain map. -/
theorem TwoTermHom.isQuasiIso_restrictZ_iff (f : TwoTermHom dP dQ) :
    IsQuasiIso f.restrictZ ↔ IsQuasiIso f := Iff.rfl

end RestrictScalars

end ArithCoh

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-! ### The structure map -/

/-- **The ring map `R → Γ(X, 𝒪_X)` of a scheme over `Spec R`.** -/
def baseHom (f : X ⟶ Spec (CommRingCat.of R)) : R →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

variable (φ : R →+* Γ(X, ⊤))

/-- The image `φ(r)|_W ∈ Γ(W, 𝒪_X)`. -/
def baseSec (W : X.Opens) (r : R) : Γ(X, W) := resO le_top (φ r)

lemma resO_baseSec {W W' : X.Opens} (h : W' ≤ W) (r : R) :
    resO h (baseSec φ W r) = baseSec φ W' r := by
  simp [baseSec]

/-- `r ↦ φ(r)|_W` is a ring map. -/
def baseSecHom (W : X.Opens) : R →+* Γ(X, W) := (resO le_top).comp φ

lemma baseSecHom_apply (W : X.Opens) (r : R) : baseSecHom φ W r = baseSec φ W r := rfl

variable (L : X.Modules)

/-- Multiplication by `φ(r)|_W` on `Γ(W, L)`. -/
def baseSmulSec (r : R) (W : X.Opens) : Γ(L, W) →+ Γ(L, W) :=
  DistribSMul.toAddMonoidHom _ (baseSec φ W r)

/-- **The base-ring action on `L`**: `r` acts by the sheaf endomorphism "multiplication by
`φ(r)`". -/
def baseAct (r : R) : modAb L ⟶ modAb L :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom (baseSmulSec φ L r W.unop)
     naturality := fun W W' i => by
       ext s
       have h := Scheme.Modules.map_smul L i.unop (baseSec φ W.unop r) s
       rw [resO_map, resO_baseSec] at h
       exact h.symm }⟩

lemma baseAct_app (r : R) (W : X.Opens) (s : Γ(L, W)) :
    (baseAct φ L r).val.app (op W) s = baseSec φ W r • s := rfl

/-- **`baseAction φ L`**: the `R`-action on the abelian sheaf underlying `L` by multiplication with
the images of `r` in `Γ(𝒪_X)`. -/
def baseAction : SheafRAction R (modAb L) where
  act := baseAct φ L
  act_one := by
    apply Sheaf.hom_ext; ext W s
    refine (baseAct_app φ L 1 W.unop s).trans ?_
    rw [← baseSecHom_apply, map_one, one_smul]
    rfl
  act_mul r s := by
    apply Sheaf.hom_ext; ext W x
    refine (baseAct_app φ L (r * s) W.unop x).trans ?_
    rw [← baseSecHom_apply, map_mul, mul_smul]
    rfl
  act_add r s := by
    apply Sheaf.hom_ext; ext W x
    refine (baseAct_app φ L (r + s) W.unop x).trans ?_
    rw [← baseSecHom_apply, map_add, add_smul]
    rfl

/-- **`H^j(X, L)` as an `R`-module**: Mathlib's derived-functor cohomology `(modAb L).H' j ⊤`
with `r` acting through the sheaf endomorphism `baseAct φ L r`. -/
abbrev HR (j : ℕ) : Type u := RH.{u, u} (baseAction φ L) j ⊤

/-! ### The `R`-linear Čech complex of `L` -/

variable (𝔘 : FiniteAffineCover X)

/-- **(B5) The actual Čech complex of `L` on `𝔘`, `R`-linearly**: `C⁰(𝔘, L) →ₗ[R] Ž¹(𝔘, L)`. -/
abbrev cechComplexR : RC0 (baseAction φ L) 𝔘.U →ₗ[R] RZ1 (baseAction φ L) 𝔘.U :=
  cechD0ZR (baseAction φ L) 𝔘.U

/-- **(B6)** `restrictScalars ℤ` of the `R`-linear Čech complex is the Round-4C `cechComplex`. -/
theorem cechComplexR_restrictScalars :
    (cechComplexR φ L 𝔘).restrictScalars ℤ = cechComplex L 𝔘 := rfl

/-- **(B3), degree 0, schemes.** `ker(cechComplexR) ≃ₗ[R] H⁰(X, L)`. -/
def cechComplexR_H0_sheaf : TwoTermH0 (cechComplexR φ L 𝔘) ≃ₗ[R] HR φ L 0 :=
  cechH0_linearEquiv (baseAction φ L) 𝔘.le_top' 𝔘.top_le

variable {L 𝔘} in
/-- **(B3), degree 1, schemes.** For `L` trivialised on `𝔘`,
`coker(cechComplexR) ≃ₗ[R] H¹(X, L)`; the underlying additive map is the Round-4C
`cover_cechH1_equiv`. -/
def cechComplexR_H1_sheaf (A : LineBundleAtlas L 𝔘) : TwoTermH1 (cechComplexR φ L 𝔘) ≃ₗ[R] HR φ L 1 :=
  cechH1_linearEquiv (baseAction φ L) 𝔘.le_top' 𝔘.top_le
    (fun i => affine_vanishing_H1 (𝔘.isAffine i) (A i))

variable {L 𝔘} in
/-- The underlying additive map of `cechComplexR_H1_sheaf` is the Round-4C one. -/
theorem cechComplexR_H1_sheaf_apply (A : LineBundleAtlas L 𝔘) (x : TwoTermH1 (cechComplexR φ L 𝔘)) :
    cechComplexR_H1_sheaf φ A x = cechComplex_H1_sheaf A x := rfl

/-- The underlying additive map of `cechComplexR_H0_sheaf` is the Round-4C one. -/
theorem cechComplexR_H0_sheaf_apply (x : TwoTermH0 (cechComplexR φ L 𝔘)) :
    cechComplexR_H0_sheaf φ L 𝔘 x = cechComplex_H0_sheaf L 𝔘 x := rfl

/-! ### The coordinate complex is `R`-linear -/

section Coordinates

/-- `Γ(W, 𝒪_X)` as an `R`-module through `φ`. -/
def ΓR (_φ : R →+* Γ(X, ⊤)) (W : X.Opens) : Type u := Γ(X, W)

instance (W : X.Opens) : CommRing (ΓR φ W) := inferInstanceAs (CommRing Γ(X, W))
instance (W : X.Opens) : Algebra R (ΓR φ W) := (baseSecHom φ W).toAlgebra

lemma ΓR_smul_def {W : X.Opens} (r : R) (a : ΓR φ W) :
    r • a = (@HMul.hMul _ _ _ instHMul (baseSec φ W r) a : Γ(X, W)) := rfl

variable {κ : Type u} (W : κ → X.Opens)

/-- Coordinate `0`-cochains as an `R`-module. -/
abbrev RCoord0 : Type u := ∀ i, ΓR φ (W i)
/-- Coordinate `1`-cochains as an `R`-module. -/
abbrev RCoord1 : Type u := ∀ i j, ΓR φ (W i ⊓ W j)
/-- Coordinate `2`-cochains as an `R`-module. -/
abbrev RCoord2 : Type u := ∀ i j k, ΓR φ (W i ⊓ W j ⊓ W k)

variable {W}

/-- The coordinate differential `d⁰` is `R`-linear. -/
def TransitionCocycle.coordD0R (g : TransitionCocycle W) : RCoord0 φ W →ₗ[R] RCoord1 φ W where
  toFun := g.coordD0
  map_add' := map_add _
  map_smul' r f := by
    ext i j
    change g.g i j * resO inf_le_right (@HMul.hMul _ _ _ instHMul (baseSec φ (W j) r) (f j)) -
        resO inf_le_left (@HMul.hMul _ _ _ instHMul (baseSec φ (W i) r) (f i)) =
      baseSec φ _ r * (g.g i j * resO inf_le_right (f j) - resO inf_le_left (f i))
    simp only [map_mul, resO_baseSec]
    ring

/-- The coordinate differential `d¹` is `R`-linear. -/
def TransitionCocycle.coordD1R (g : TransitionCocycle W) : RCoord1 φ W →ₗ[R] RCoord2 φ W where
  toFun := g.coordD1
  map_add' := map_add _
  map_smul' r c := by
    ext i j k
    change resO (triple_le₁₂ (X := X.toTopCat) W i j k)
          (@HMul.hMul _ _ _ instHMul (baseSec φ (W i ⊓ W j) r) (c i j)) +
        resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g.g i j) *
          resO (triple_le₂₃ (X := X.toTopCat) W i j k)
            (@HMul.hMul _ _ _ instHMul (baseSec φ (W j ⊓ W k) r) (c j k)) -
        resO (triple_le₁₃ (X := X.toTopCat) W i j k)
          (@HMul.hMul _ _ _ instHMul (baseSec φ (W i ⊓ W k) r) (c i k)) =
      baseSec φ _ r * (resO (triple_le₁₂ (X := X.toTopCat) W i j k) (c i j) +
        resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g.g i j) *
          resO (triple_le₂₃ (X := X.toTopCat) W i j k) (c j k) -
        resO (triple_le₁₃ (X := X.toTopCat) W i j k) (c i k))
    simp only [map_mul, resO_baseSec]
    ring

/-- Coordinate cocycles, an `R`-submodule. -/
abbrev TransitionCocycle.coordZ1R (g : TransitionCocycle W) : Submodule R (RCoord1 φ W) :=
  LinearMap.ker (g.coordD1R φ)

/-- **The trivialised line-bundle Čech complex, `R`-linearly** (the coordinate differential
`(d⁰f)ᵢⱼ = gᵢⱼ fⱼ - fᵢ` with values in the coordinate cocycles). -/
def TransitionCocycle.coordD0ZR (g : TransitionCocycle W) : RCoord0 φ W →ₗ[R] g.coordZ1R φ :=
  (g.coordD0R φ).codRestrict _ (fun f => g.coordD1_coordD0 f)

variable {L}

/-- `R`-linear `TrivializedLineBundleCechComplex` of a line-bundle atlas; its underlying additive
map is the Round-4C `TrivializedLineBundleCechComplex A` (`trivializedCechComplexR_coe`). -/
abbrev trivializedCechComplexR (A : ∀ i, ModuleTrivialOn L (W i)) :
    RCoord0 φ W →ₗ[R] (transitionCocycle A).coordZ1R φ :=
  (transitionCocycle A).coordD0ZR φ

theorem trivializedCechComplexR_coe (A : ∀ i, ModuleTrivialOn L (W i)) (f : RCoord0 φ W) :
    ((trivializedCechComplexR φ A f : RCoord1 φ W) : CoordC1 W) =
      (TrivializedLineBundleCechComplex A f : CoordC1 W) := rfl

/-- The local frames identify the actual `0`-cochains of `L` with coordinate cochains,
`R`-linearly. -/
def frameC0R (A : ∀ i, ModuleTrivialOn L (W i)) : RC0 (baseAction φ L) W ≃ₗ[R] RCoord0 φ W :=
  { frameC0 A with
    map_smul' := fun r b => by
      ext i
      change (A i).e (W i) le_rfl ((baseAct φ L r).val.app (op (W i)) (b i)) =
        baseSec φ (W i) r * (A i).e (W i) le_rfl (b i)
      rw [baseAct_app, LinearEquiv.map_smul, smul_eq_mul] }

/-- The local frames identify the actual `1`-cochains with coordinate cochains, `R`-linearly. -/
def frameC1R (A : ∀ i, ModuleTrivialOn L (W i)) : RC1 (baseAction φ L) W ≃ₗ[R] RCoord1 φ W :=
  { frameC1 A with
    map_smul' := fun r c => by
      ext i j
      change (A i).e (W i ⊓ W j) inf_le_left
          ((baseAct φ L r).val.app (op (W i ⊓ W j)) (c i j)) =
        baseSec φ (W i ⊓ W j) r * (A i).e (W i ⊓ W j) inf_le_left (c i j)
      rw [baseAct_app, LinearEquiv.map_smul, smul_eq_mul] }

/-- **The frame identification is an `R`-linear chain map** from the actual Čech complex of `L`
to the coordinate complex (degree-one component on all cochains). -/
theorem frameC1R_cechD0R (A : ∀ i, ModuleTrivialOn L (W i)) (b : RC0 (baseAction φ L) W) :
    frameC1R φ A (cechD0R (baseAction φ L) W b) =
      (transitionCocycle A).coordD0R φ (frameC0R φ A b) :=
  frameC1_cechD0 A b

/-- **Frame change, `R`-linearly**, degree 0: `f ↦ (hᵢ fᵢ)ᵢ`. -/
def frameChangeC0R (A A' : ∀ i, ModuleTrivialOn L (W i)) : RCoord0 φ W ≃ₗ[R] RCoord0 φ W :=
  (frameC0R φ A).symm.trans (frameC0R φ A')

/-- **Frame change, `R`-linearly**, degree 1: `c ↦ (hᵢ cᵢⱼ)ᵢⱼ`. -/
def frameChangeC1R (A A' : ∀ i, ModuleTrivialOn L (W i)) : RCoord1 φ W ≃ₗ[R] RCoord1 φ W :=
  (frameC1R φ A).symm.trans (frameC1R φ A')

theorem frameChangeC0R_apply (A A' : ∀ i, ModuleTrivialOn L (W i)) (f : RCoord0 φ W) :
    frameChangeC0R φ A A' f = frameChangeC0 A A' f := rfl

theorem frameChangeC1R_apply (A A' : ∀ i, ModuleTrivialOn L (W i)) (c : RCoord1 φ W) :
    frameChangeC1R φ A A' c = frameChangeC1 A A' c := rfl

/-- The `R`-linear frame-change maps form a chain map between the coordinate complexes. -/
theorem frameChangeC1R_coordD0R (A A' : ∀ i, ModuleTrivialOn L (W i)) (f : RCoord0 φ W) :
    frameChangeC1R φ A A' ((transitionCocycle A).coordD0R φ f) =
      (transitionCocycle A').coordD0R φ (frameChangeC0R φ A A' f) :=
  frameChangeC1_coordD0 A A' f

end Coordinates

/-! ### (B4) Refinement is `R`-linear -/

section Refinement

variable {L} {𝔘} {𝔙 : FiniteAffineCover X} (τ : 𝔙.ι → 𝔘.ι) (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j))

/-- **(B4)** The refinement chain map `Č(𝔘, L) → Č(𝔙, L)`, `R`-linearly. -/
def cechRefineR : TwoTermHom (cechComplexR φ L 𝔘) (cechComplexR φ L 𝔙) where
  f0 :=
    { toFun := refine0 (X := X.toTopCat) τ hτ (modAb L)
      map_add' := map_add _
      map_smul' := fun r b => by
        ext j
        exact (sres_naturality (baseAct φ L r) (hτ j) (b (τ j))).symm }
  f1 :=
    { toFun := refineZ (X := X.toTopCat) (F := modAb L) τ hτ
      map_add' := map_add _
      map_smul' := fun r c => by
        apply Subtype.ext
        ext j k
        exact (sres_naturality (baseAct φ L r) (inf_le_inf_refine (X := X.toTopCat) τ hτ j k)
          ((c : RC1 (baseAction φ L) 𝔘.U) (τ j) (τ k))).symm }
  comm := LinearMap.ext fun b => (refineZ_cechD0Z (X := X.toTopCat) τ hτ b).symm

/-- `cechRefineR` restricts to the Round-4C refinement map. -/
theorem cechRefineR_restrictZ : (cechRefineR φ τ hτ (L := L)).restrictZ = cechRefine τ hτ := rfl

/-- **(B4)** The `R`-linear refinement map is a quasi-isomorphism. -/
theorem cechRefineR_isQuasiIso (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L 𝔙) :
    IsQuasiIso (cechRefineR φ τ hτ (L := L)) :=
  (TwoTermHom.isQuasiIso_restrictZ_iff _).1 (cover_refine_isQuasiIso τ hτ A B)

end Refinement

end ArithCoh.Curves
