module

public import RequestProject.PNCohomology.CechLaurent
public import RequestProject.BaseLinear.SchemeAction

/-!
# Iteration 3 (III): the structure morphism `ℙᴺ_R → Spec R` and the `R`-module structure

* `constZeroN : R →+* (R[X₀,…,X_N])₀`, `r ↦ C r`;
* **`pnStruct R N : ℙᴺ_R ⟶ Spec R`**: Mathlib's `Proj.toSpecZero` (the actual degree-zero
  structure map) followed by `Spec ((R[X])₀) → Spec R`;
* `res_baseHom_pnStruct`: the image of `r` in `Γ(ℙᴺ, 𝒪)` restricts on every `D₊(f)`
  (`f` homogeneous of positive degree) to the constant `r/1 ∈ (S_f)_0` — so the Round-4D base action
  `baseAction (baseHom (pnStruct R N))` is the constant base action on sections;
* `Λ_baseAct`: the Laurent coordinates `Λ` are `R`-linear for this action.

The `R`-module structure on `H^q(ℙᴺ_R, O(n))` used in every final statement is
`HR (baseHom (pnStruct R N)) (PNTwist R N n) q`, i.e. `r` acts by the sheaf endomorphism
"multiplication by the image of `r` under the actual structure morphism".
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial HomogeneousLocalization
  ArithCoh.Projective ArithCoh.PN ArithCoh.Laurent ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.Geom

variable (R : Type) [CommRing R] (N : ℕ)

/-- Constants `R → (R[X₀,…,X_N])₀`. -/
abbrev constZeroN : R →+* grading R N 0 := ArithCoh.Projective.constants R N

/-- The canonical structure morphism, shared with the projective geometry and twist-generation chain. -/
abbrev pnStruct : space R N ⟶ Spec (CommRingCat.of R) :=
  ArithCoh.Projective.structureMap R N

variable {R N}

/-- Constants in a homogeneous localization. -/
def cstN (f : MvPolynomial (Fin (N + 1)) R) : R →+* Away (grading R N) f :=
  (algebraMap (grading R N 0) (Away (grading R N) f)).comp (constZeroN R N)

lemma val_cstN (f : MvPolynomial (Fin (N + 1)) R) (r : R) :
    (cstN f r).val = algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away f) (C r) := by
  change Localization.mk (C r) 1 = _
  rw [Localization.mk_one_eq_algebraMap]

lemma basicOpen_ι_pnStruct {f : MvPolynomial (Fin (N + 1)) R} {m : ℕ} (hf : f ∈ grading R N m)
    (hm : 0 < m) :
    (Proj.basicOpen (grading R N) f).ι ≫ pnStruct R N =
      Proj.basicOpenToSpec (grading R N) f ≫ Spec.map (CommRingCat.ofHom (cstN f)) := by
  have h : (Proj.basicOpen (grading R N) f).ι =
      (Proj.basicOpenIsoSpec (grading R N) f hf hm).hom ≫ Proj.awayι (grading R N) f hf hm := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [h, pnStruct, ArithCoh.Projective.structureMap, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    Proj.basicOpenIsoSpec_hom]
  rfl

/-- **The base map of the actual structure morphism restricted to `D₊(f)` is the constant map
`r ↦ r/1 ∈ (S_f)_0`.** -/
theorem res_baseHom_pnStruct {f : MvPolynomial (Fin (N + 1)) R} {m : ℕ} (hf : f ∈ grading R N m)
    (hm : 0 < m) (r : R) :
    resO (le_top : Proj.basicOpen (grading R N) f ≤ ⊤) (baseHom (pnStruct R N) r) =
      (Proj.awayToSection (grading R N) f).hom (cstN f r) := by
  have h := congrArg (fun g => (Scheme.Hom.appTop g ≫
      (Proj.basicOpen (grading R N) f).topIso.hom).hom
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) (basicOpen_ι_pnStruct hf hm)
  simp only [Scheme.Hom.comp_appTop, Category.assoc] at h
  rw [show (Proj.basicOpenToSpec (grading R N) f).appTop =
    (Proj.basicOpenToSpec (grading R N) f).app ⊤ from rfl,
    Proj.basicOpenToSpec_app_top] at h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    CommRingCat.hom_comp, RingHom.comp_apply] at h
  have e : (Scheme.ΓSpecIso (CommRingCat.of (Away (grading R N) f))).hom.hom
      ((Spec.map (CommRingCat.ofHom (cstN (R := R) f))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) = cstN f r := by
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
    simp
  rw [e] at h
  rw [← h]
  simp only [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma single_zero_mul (r : R) (x : LR R N) : AddMonoidAlgebra.single 0 r * x = r • x := by
  refine Finsupp.ext fun a => ?_
  rw [AddMonoidAlgebra.single_mul_apply_aux (m₂ := a) (fun m' _ => by simp), Finsupp.smul_apply,
    smul_eq_mul]

variable (R N) in
/-- The base ring map of `ℙᴺ_R`. -/
abbrev pnBase : R →+* Γ(space R N, ⊤) := baseHom (pnStruct R N)

/-- **The Laurent coordinates are `R`-linear** for the base action of the structure morphism. -/
theorem Λ_baseAct (n : ℤ) {I : Finset (Fin (N + 1))} (hI : I.Nonempty) (r : R)
    (s : Γ(PNTwist R N n, stdInter R N I)) :
    Λ n hI ((baseAct (pnBase R N) (PNTwist R N n) r).val.app (op (stdInter R N I)) s) =
      r • Λ n hI s := by
  rw [baseAct_app, Λ_apply, Λ_apply]
  have h1 : twistRes n (stdInter_eq_basicOpen (R := R) I).ge
      (baseSec (pnBase R N) (stdInter R N I) r • s) =
      (Proj.awayToSection (grading R N) (Xprod R N I)).hom (cstN (Xprod R N I) r) •
        twistRes n (stdInter_eq_basicOpen (R := R) I).ge s := by
    rw [twistRes, Scheme.Modules.map_smul, resO_map, baseSec, resO_resO,
      res_baseHom_pnStruct (Xprod_mem I) (card_pos.2 hI)]
  rw [h1, ← away_smul_def, LinearEquiv.map_smul, Submodule.coe_smul, Algebra.smul_def,
    HomogeneousLocalization.algebraMap_apply, map_mul, val_cstN, ell_algebraMap, polyToL_C]
  exact single_zero_mul _ _

end ArithCoh.PNCoh
