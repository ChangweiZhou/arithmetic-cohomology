import RequestProject.BaseLinear.SchemeAction
import RequestProject.Deligne.Noether.ZariskiCore

/-! # Zariski connectedness, scheme side (G1, G2, G5): section rings of an affine cover

For a scheme `X` with a ring map `φ : R → Γ(X, ⊤)`:

* (G1) `resAlg`: restriction `Γ(W) → Γ(W')` as an `R`-algebra map of the `ΓR φ` rings;
  `coverRestrL`, `coverRestrR`: the two restrictions to `Wᵢ ∩ Wⱼ`.
* (G2) `cech_H0_of_global`: if `W` covers `X` and every global section comes from `R`, then the
  kernel of `cechRingD0` (on the section rings) is `R` (sheaf gluing).
* (G5) `fromSpec_comp_structure`, `fromSpec_over`: for an affine open `U` and `f : X → Spec R`,
  the point `fromSpec P` of `X` lies over `P ∩ R` (the prime pulled back along
  `R → Γ(X, U)`, `baseSecHom (baseHom f) U`). `comap_res_fromSpec`: `fromSpec` is compatible
  with restriction `Γ(U) → Γ(V)` for affine `V ≤ U`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Curves ArithCoh.Geom

namespace ArithCoh.Deligne.Noether

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- (G1) Restriction `Γ(W, 𝒪_X) → Γ(W', 𝒪_X)` as an `R`-algebra map. -/
def resAlg {W W' : X.Opens} (h : W' ≤ W) : ΓR φ W →ₐ[R] ΓR φ W' :=
  { (resO h : ΓR φ W →+* ΓR φ W') with
    commutes' := fun r => resO_baseSec φ h r }

theorem resAlg_apply {W W' : X.Opens} (h : W' ≤ W) (s : ΓR φ W) :
    resAlg φ h s = resO h s := rfl

variable {ι : Type u} (W : ι → X.Opens)

/-- (G1) `Γ(Wᵢ) → Γ(Wᵢ ∩ Wⱼ)`. -/
abbrev coverRestrL (i j : ι) : ΓR φ (W i) →ₐ[R] ΓR φ (W i ⊓ W j) := resAlg φ inf_le_left

/-- (G1) `Γ(Wⱼ) → Γ(Wᵢ ∩ Wⱼ)`. -/
abbrev coverRestrR (i j : ι) : ΓR φ (W j) →ₐ[R] ΓR φ (W i ⊓ W j) := resAlg φ inf_le_right

/-- **(G2) `H⁰` of the Čech complex of section rings is `R`**, when `W` covers `X` and every
global section of `𝒪_X` comes from `R`: a family with `sᵢ|ᵢⱼ = sⱼ|ᵢⱼ` glues (sheaf condition) to a
global section `φ a`, so `sᵢ = a`. -/
theorem cech_H0_of_global (hcov : iSup W = ⊤) (hΓ : ∀ t : Γ(X, ⊤), ∃ a : R, φ a = t)
    (s : ∀ i, ΓR φ (W i)) (hs : cechRingD0 (coverRestrL φ W) (coverRestrR φ W) s = 0) :
    ∃ a : R, ∀ i, s i = algebraMap R (ΓR φ (W i)) a := by
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 W s := by
    intro i j
    have h := congrFun (congrFun hs i) j
    rw [cechRingD0_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero] at h
    exact h
  obtain ⟨t, ht, -⟩ :=
    X.sheaf.existsUnique_gluing' W ⊤ (fun i => homOfLE le_top) hcov.ge s hcomp
  obtain ⟨a, rfl⟩ := hΓ t
  exact ⟨a, fun i => (ht i).symm⟩

/-! ### (G5) points of affine charts over `Spec R` -/

variable (f : X ⟶ Spec (CommRingCat.of R))

/-- `f` factors through `X → Spec Γ(X, ⊤)` via `R → Γ(X, ⊤)`. -/
theorem eq_toSpecΓ_comp :
    f = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop) := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- On an affine chart, `Spec Γ(X, U) → X → Spec R` is `Spec` of `R → Γ(X, ⊤) → Γ(X, U)`. -/
theorem fromSpec_comp_structure {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE le_top).op) := by
  conv_lhs => rw [eq_toSpecΓ_comp f]
  rw [IsAffineOpen.fromSpec_toSpecΓ_assoc, ← Spec.map_comp, Category.assoc]

/-- **The point `fromSpec P` lies over `P ∩ R`.** -/
theorem fromSpec_over {U : X.Opens} (hU : IsAffineOpen U) (P : Spec Γ(X, U)) :
    (f (hU.fromSpec P)).asIdeal =
      Ideal.comap (algebraMap R (ΓR (baseHom f) U)) (P : PrimeSpectrum Γ(X, U)).asIdeal := by
  have h := congrArg (fun g : Spec Γ(X, U) ⟶ Spec (CommRingCat.of R) => g P)
    (fromSpec_comp_structure f hU)
  simp only [Scheme.Hom.comp_apply, Spec.map_apply] at h
  rw [h]
  rfl

/-- `fromSpec` is compatible with restriction: for affine `V ≤ U` and a prime `Q` of `Γ(X, V)`,
`fromSpec_U (Q ∩ Γ(X, U)) = fromSpec_V Q`. -/
theorem comap_res_fromSpec {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) (Q : Spec Γ(X, V)) :
    hU.fromSpec (PrimeSpectrum.comap (resO h) Q : PrimeSpectrum Γ(X, U)) = hV.fromSpec Q := by
  have e := congrArg (fun g : Spec Γ(X, V) ⟶ X => g Q)
    (IsAffineOpen.map_fromSpec hU hV (homOfLE h).op)
  simp only [Scheme.Hom.comp_apply, Spec.map_apply] at e
  exact e

end ArithCoh.Deligne.Noether
