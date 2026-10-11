import RequestProject.Vasiu.ModuleSectionBasicOpenLocalization

/-! # Actual denominator clearing under open-immersion restriction

The image/basic-open equality is used through literal section transport.
The restricted scalar action is the inverse of the actual structure-sheaf
isomorphism of the open immersion.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- Actual numerators and power torsion for every function on an original open. -/
def HasBasicOpenClearing {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) : Prop :=
  (∀ (b : Γ(X, U)) (x : Γ(M, X.basicOpen b)),
    ∃ (n : ℕ) (y : Γ(M, U)),
      M.presheaf.map (homOfLE (X.basicOpen_le b)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le b)).op b) ^ n • x) ∧
  (∀ (b : Γ(X, U)) (x : Γ(M, U)),
    M.presheaf.map (homOfLE (X.basicOpen_le b)).op x = 0 →
      ∃ n : ℕ, b ^ n • x = 0)

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (V : X.Opens) (b : Γ(X, V))

private theorem restrict_basicOpen_numerator
    (h : HasBasicOpenClearing M (f ''ᵁ V))
    (x : Γ(M.restrict f, X.basicOpen b)) :
    ∃ (n : ℕ) (y : Γ(M.restrict f, V)),
      (M.restrict f).presheaf.map (homOfLE (X.basicOpen_le b)).op y =
        (X.presheaf.map (homOfLE (X.basicOpen_le b)).op b) ^ n • x := by
  let c := (f.appIso V).inv b
  let i := homOfLE (X.basicOpen_le b)
  let j : Y.basicOpen c ⟶ f ''ᵁ X.basicOpen b :=
    eqToHom (Scheme.image_basicOpen f b).symm
  have hres (y : Γ(M, f ''ᵁ V)) :
      M.presheaf.map j.op (M.presheaf.map (f.opensFunctor.map i).op y) =
        M.presheaf.map (homOfLE (Y.basicOpen_le c)).op y := by
    rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
    congr 2
  have hcoeff : Y.presheaf.map j.op
      ((f.appIso (X.basicOpen b)).inv (X.presheaf.map i.op b)) =
        Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op c := by
    have hn := ConcreteCategory.congr_hom (f.appIso_inv_naturality i.op) b
    change (f.appIso (X.basicOpen b)).inv (X.presheaf.map i.op b) =
      Y.presheaf.map (f.opensFunctor.map i).op c at hn
    rw [hn, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp]
    congr 2
  obtain ⟨n, y, hy⟩ := h.1 c (M.presheaf.map j.op x)
  refine ⟨n, y, ?_⟩
  change M.presheaf.map (f.opensFunctor.map i).op y =
    HSMul.hSMul (α := Γ(Y, f ''ᵁ X.basicOpen b)) (β := Γ(M, f ''ᵁ X.basicOpen b))
      ((f.appIso (X.basicOpen b)).inv ((X.presheaf.map i.op b) ^ n)) x
  rw [map_pow]
  apply (ConcreteCategory.bijective_of_isIso (M.presheaf.map j.op)).injective
  rw [hres, M.map_smul, map_pow, hcoeff]
  exact hy

private theorem restrict_basicOpen_power_kernel
    (h : HasBasicOpenClearing M (f ''ᵁ V))
    (x : Γ(M.restrict f, V))
    (hx : (M.restrict f).presheaf.map (homOfLE (X.basicOpen_le b)).op x = 0) :
    ∃ n : ℕ, b ^ n • x = 0 := by
  let c := (f.appIso V).inv b
  let j : Y.basicOpen c ⟶ f ''ᵁ X.basicOpen b :=
    eqToHom (Scheme.image_basicOpen f b).symm
  have hz := congrArg (M.presheaf.map j.op) hx
  change M.presheaf.map j.op
    (M.presheaf.map (f.opensFunctor.map (homOfLE (X.basicOpen_le b))).op x) =
      M.presheaf.map j.op 0 at hz
  rw [map_zero, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp] at hz
  have he : (f.opensFunctor.map (homOfLE (X.basicOpen_le b))).op ≫ j.op =
      (homOfLE (Y.basicOpen_le c)).op := Subsingleton.elim _ _
  rw [he] at hz
  obtain ⟨n, hn⟩ := h.2 c x hz
  refine ⟨n, ?_⟩
  change HSMul.hSMul (α := Γ(Y, f ''ᵁ V)) (β := Γ(M, f ''ᵁ V))
    ((f.appIso V).inv (b ^ n)) x = 0
  rw [map_pow]
  exact hn

/-- The original restricted sheaf inherits actual numerator and power-torsion
statements through the open immersion, with no added geometric assumption. -/
theorem HasBasicOpenClearing.restrict
    (h : HasBasicOpenClearing M (f ''ᵁ V)) :
    HasBasicOpenClearing (M.restrict f) V := by
  constructor
  · intro b x
    exact restrict_basicOpen_numerator f M V b h x
  · intro b x hx
    exact restrict_basicOpen_power_kernel f M V b h x hx

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.HasBasicOpenClearing.restrict
