module

public import RequestProject.Geometry.P1Scheme
public import RequestProject.Geometry.TwoChartGluing
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The standard charts of `ℙ¹_R = Proj R[X₀,X₁]` at the level of schemes and sections

* `U₀ = D₊(X₀)`, `U₁ = D₊(X₁)` (Mathlib's `Proj.basicOpen`), `U₀ ⊔ U₁ = ⊤` (`P1_cover`),
  `D₊(X₀X₁) = U₀ ⊓ U₁` (`basicOpen_Xprod`);
* scheme isomorphisms `U₀ ≅ Spec R[x]`, `U₁ ≅ Spec R[y]`, `U₀ ⊓ U₁ ≅ Spec R[x,x⁻¹]`
  (`chartSchemeIso₀`, `chartSchemeIso₁`, `overlapSchemeIso`), built from Mathlib's
  `Proj.basicOpenIsoSpec` and the explicit ring isomorphisms of `P1Scheme.lean`;
* ring isomorphisms of sections `Γ(U₀,𝒪) ≃+* R[x]`, `Γ(U₁,𝒪) ≃+* R[y]`,
  `Γ(U₀⊓U₁,𝒪) ≃+* R[x,x⁻¹]` (`secEquiv₀`, `secEquiv₁`, `secEquiv₀₁`), under which the
  restriction maps of the structure sheaf are `f(x) ↦ f(x)` (`secEquiv₀₁_res₀`) and
  `g(y) ↦ g(x⁻¹)` (`secEquiv₀₁_res₁`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization ArithCoh.Geom

namespace ArithCoh.P1Geom

universe u

variable (R : Type u) [CommRing R]

/-- The standard open `U₀ = D₊(X₀)`. -/
abbrev U₀ : (P1Proj R).Opens := Proj.basicOpen (P1Grading R) (Xc 0)

/-- The standard open `U₁ = D₊(X₁)`. -/
abbrev U₁ : (P1Proj R).Opens := Proj.basicOpen (P1Grading R) (Xc 1)

/-- **The two standard opens cover `ℙ¹_R`.** -/
theorem P1_cover : U₀ R ⊔ U₁ R = ⊤ := by
  have := Proj.iSup_basicOpen_eq_top' (P1Grading R) (Xc (R := R))
    (fun i => ⟨1, Xc_mem i⟩) adjoin_Xc_eq_top
  rw [← this]
  apply le_antisymm
  · exact sup_le (le_iSup (fun i => Proj.basicOpen (P1Grading R) (Xc i)) 0)
      (le_iSup (fun i => Proj.basicOpen (P1Grading R) (Xc i)) 1)
  · exact iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right]

lemma basicOpen_Xprod : Proj.basicOpen (P1Grading R) (Xprod (R := R)) = U₀ R ⊓ U₁ R :=
  Proj.basicOpen_mul _ _ _

/-! ### Scheme-level chart isomorphisms -/

/-- **`U₀ ≅ Spec R[x]`**, `x = X₁/X₀`. -/
def chartSchemeIso₀ : (U₀ R).toScheme ≅ Spec (CommRingCat.of (Polynomial R)) :=
  Proj.basicOpenIsoSpec (P1Grading R) (Xc 0) (Xc_mem 0) one_pos ≪≫
    Scheme.Spec.mapIso (chartEquiv (R := R) 0 1 zero_ne_one_fin2).symm.toCommRingCatIso.op

/-- **`U₁ ≅ Spec R[y]`**, `y = X₀/X₁`. -/
def chartSchemeIso₁ : (U₁ R).toScheme ≅ Spec (CommRingCat.of (Polynomial R)) :=
  Proj.basicOpenIsoSpec (P1Grading R) (Xc 1) (Xc_mem 1) one_pos ≪≫
    Scheme.Spec.mapIso (chartEquiv (R := R) 1 0 one_ne_zero_fin2).symm.toCommRingCatIso.op

/-- **`U₀ ⊓ U₁ ≅ Spec R[x,x⁻¹]`**. -/
def overlapSchemeIso : (U₀ R ⊓ U₁ R).toScheme ≅ Spec (CommRingCat.of (LaurentPolynomial R)) :=
  (P1Proj R).isoOfEq (basicOpen_Xprod R).symm ≪≫
    Proj.basicOpenIsoSpec (P1Grading R) (Xprod (R := R)) (Xprod_mem) (by norm_num) ≪≫
    Scheme.Spec.mapIso (overlapEquiv (R := R)).symm.toCommRingCatIso.op

/-! ### Section-level chart isomorphisms -/

variable {R}

/-- `Γ(D₊(f), 𝒪) ≃+* Away f` (Mathlib's `Proj.basicOpenIsoAway`). -/
def secAway (f : MvPolynomial (Fin 2) R) {m : ℕ} (hf : f ∈ P1Grading R m) (hm : 0 < m) :
    Γ(P1Proj R, Proj.basicOpen (P1Grading R) f) ≃+* Away (P1Grading R) f :=
  (Proj.basicOpenIsoAway (P1Grading R) f hf hm).symm.commRingCatIsoToRingEquiv

lemma secAway_symm_apply (f : MvPolynomial (Fin 2) R) {m : ℕ} (hf : f ∈ P1Grading R m)
    (hm : 0 < m) (a : Away (P1Grading R) f) :
    (secAway f hf hm).symm a = (Proj.awayToSection (P1Grading R) f).hom a := rfl

variable (R) in
/-- `Γ(U₀, 𝒪) ≃+* R[x]`. -/
def secEquiv₀ : Γ(P1Proj R, U₀ R) ≃+* Polynomial R :=
  (secAway (Xc 0) (Xc_mem 0) one_pos).trans (chartEquiv 0 1 zero_ne_one_fin2)

variable (R) in
/-- `Γ(U₁, 𝒪) ≃+* R[y]`. -/
def secEquiv₁ : Γ(P1Proj R, U₁ R) ≃+* Polynomial R :=
  (secAway (Xc 1) (Xc_mem 1) one_pos).trans (chartEquiv 1 0 one_ne_zero_fin2)

variable (R) in
/-- Restriction along the equality `U₀ ⊓ U₁ = D₊(X₀X₁)`, as a ring isomorphism. -/
def overlapResEquiv :
    Γ(P1Proj R, U₀ R ⊓ U₁ R) ≃+* Γ(P1Proj R, Proj.basicOpen (P1Grading R) (Xprod (R := R))) :=
  RingEquiv.ofRingHom (resO (basicOpen_Xprod R).le) (resO (basicOpen_Xprod R).ge)
    (by ext s; simp) (by ext s; simp)

variable (R) in
/-- `Γ(U₀ ⊓ U₁, 𝒪) ≃+* R[x, x⁻¹]`. -/
def secEquiv₀₁ : Γ(P1Proj R, U₀ R ⊓ U₁ R) ≃+* LaurentPolynomial R :=
  (overlapResEquiv R).trans ((secAway (Xprod (R := R)) Xprod_mem (by norm_num)).trans
    overlapEquiv)

lemma awayToSection_res {f g x : MvPolynomial (Fin 2) R} {e : ℕ} (hg : g ∈ P1Grading R e)
    (hx : x = f * g) (a : Away (P1Grading R) f) (h : Proj.basicOpen (P1Grading R) x ≤
      Proj.basicOpen (P1Grading R) f) :
    resO h ((Proj.awayToSection (P1Grading R) f).hom a) =
      (Proj.awayToSection (P1Grading R) x).hom (awayMap (P1Grading R) hg hx a) := by
  have := congrArg (fun φ => φ.hom a) (Proj.awayMap_awayToSection (P1Grading R) hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at this
  rw [this]
  rfl

/-- **Restriction from `U₀` to `U₀ ⊓ U₁` in chart coordinates: `f(x) ↦ f(x)`.** -/
theorem secEquiv₀₁_res₀ (s : Γ(P1Proj R, U₀ R)) :
    secEquiv₀₁ R (resO inf_le_left s) = Polynomial.toLaurent (secEquiv₀ R s) := by
  obtain ⟨a, rfl⟩ := (secAway (Xc 0) (Xc_mem (R := R) 0) one_pos).symm.surjective s
  simp only [secEquiv₀₁, secEquiv₀, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change overlapEquiv ((secAway _ _ _) (resO _ (resO _ ((secAway _ _ _).symm a)))) = _
  rw [resO_resO, secAway_symm_apply,
    awayToSection_res (Xc_mem 1) rfl a, ← secAway_symm_apply _ Xprod_mem (by norm_num),
    RingEquiv.apply_symm_apply, overlapEquiv_resLeft]

/-- **Restriction from `U₁` to `U₀ ⊓ U₁` in chart coordinates: `g(y) ↦ g(x⁻¹)`.** -/
theorem secEquiv₀₁_res₁ (t : Γ(P1Proj R, U₁ R)) :
    secEquiv₀₁ R (resO inf_le_right t) =
      LaurentPolynomial.invert (Polynomial.toLaurent (secEquiv₁ R t)) := by
  obtain ⟨a, rfl⟩ := (secAway (Xc 1) (Xc_mem (R := R) 1) one_pos).symm.surjective t
  simp only [secEquiv₀₁, secEquiv₁, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  change overlapEquiv ((secAway _ _ _) (resO _ (resO _ ((secAway _ _ _).symm a)))) = _
  rw [resO_resO, secAway_symm_apply,
    awayToSection_res (Xc_mem 0) (mul_comm _ _) a, ← secAway_symm_apply _ Xprod_mem (by norm_num),
    RingEquiv.apply_symm_apply, overlapEquiv_resRight]

end ArithCoh.P1Geom
