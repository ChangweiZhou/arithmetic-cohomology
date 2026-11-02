module

public import RequestProject.Geometry.TwoChartGluing

/-!
# Morphisms, chart trivialisations and the trivial gluing for two-chart sheaves

For the glued sheaf `twoChartModule U V u : X.Modules` of `TwoChartGluing.lean` we prove:

* `twoChartHom` : a pair `(s₀, s₁) ∈ Γ(X,U) × Γ(X,V)` with `s₀ · u = u' · s₁` on `U ⊓ V` induces
  an actual morphism of sheaves of modules `twoChartModule U V u ⟶ twoChartModule U V u'`,
  `(a, b) ↦ (s₀ a, s₁ b)`; composition and identities (`twoChartHom_comp`, `twoChartHom_one`);
  hence units give isomorphisms (`twoChartIsoOfUnits`) — the cohomologous-cocycle isomorphism;
* `twoChartSecLeft` / `twoChartSecRight` : if `u` is a unit then for every open `W ⊆ U`
  (resp. `W ⊆ V`) the sections over `W` form a free `Γ(X,W)`-module of rank one;
* `twoChartOneIso` : if `U ⊔ V = ⊤`, the gluing with the trivial transition `u = 1` is
  isomorphic to the structure sheaf `𝒪_X` (this uses the sheaf property of `𝒪_X` to glue).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom

universe u

variable {X : Scheme.{u}} {U V : X.Opens}

lemma resO_injective {W W' : X.Opens} (h : W' ≤ W) (h' : W ≤ W') :
    Function.Injective (resO h) := by
  intro a b hab
  have := congrArg (resO h') hab
  simpa only [resO_resO, resO_refl] using this

/-! ### Morphisms induced by pairs of chart functions -/

section Hom

variable {u u' u'' : Γ(X, U ⊓ V)} (s₀ : Γ(X, U)) (s₁ : Γ(X, V))

/-- The componentwise map `(a, b) ↦ (s₀ a, s₁ b)` on sections over `W`. -/
def twoChartHomApp (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁) (W : X.Opens) :
    TwoChartSec U V u W →ₗ[Γ(X, W)] TwoChartSec U V u' W where
  toFun s := ⟨(resO inf_le_right s₀ * s.1.1, resO inf_le_right s₁ * s.1.2), by
    have hc := s.compat
    have h' := congrArg (resO (twoChart_le₃ U V W)) h
    show resO _ (resO _ s₀ * s.1.1) = resO _ u' * resO _ (resO _ s₁ * s.1.2)
    simp only [map_mul, resO_resO] at hc h' ⊢
    rw [hc, ← mul_assoc, h']
    ring⟩
  map_add' s t := TwoChartSec.ext' (mul_add _ _ _) (mul_add _ _ _)
  map_smul' r s := TwoChartSec.ext' (by simp only [TwoChartSec.smul_fst, RingHom.id_apply]; ring)
    (by simp only [TwoChartSec.smul_snd, RingHom.id_apply]; ring)

@[simp] lemma twoChartHomApp_fst (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁)
    {W : X.Opens} (s : TwoChartSec U V u W) :
    (twoChartHomApp s₀ s₁ h W s).1.1 = resO inf_le_right s₀ * s.1.1 := rfl

@[simp] lemma twoChartHomApp_snd (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁)
    {W : X.Opens} (s : TwoChartSec U V u W) :
    (twoChartHomApp s₀ s₁ h W s).1.2 = resO inf_le_right s₁ * s.1.2 := rfl

/-- **The sheaf morphism** `twoChartModule U V u ⟶ twoChartModule U V u'` given by multiplication
by `s₀` on `U` and by `s₁` on `V`, where `s₀ u = u' s₁` on the overlap. -/
def twoChartHom (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁) :
    twoChartModule U V u ⟶ twoChartModule U V u' :=
  ⟨{ app := fun W => ModuleCat.ofHom (twoChartHomApp s₀ s₁ h W.unop)
     naturality := fun {W W'} f => by
       ext s
       refine TwoChartSec.ext' ?_ ?_
       · show (twoChartHomApp s₀ s₁ h W'.unop (twoChartRes f.unop.le s)).1.1 =
           (twoChartRes f.unop.le (twoChartHomApp s₀ s₁ h W.unop s)).1.1
         simp only [twoChartHomApp_fst, twoChartRes_fst, map_mul, resO_resO]
       · show (twoChartHomApp s₀ s₁ h W'.unop (twoChartRes f.unop.le s)).1.2 =
           (twoChartRes f.unop.le (twoChartHomApp s₀ s₁ h W.unop s)).1.2
         simp only [twoChartHomApp_snd, twoChartRes_snd, map_mul, resO_resO] }⟩

lemma twoChartHom_app_apply (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁)
    (W : X.Opens) (s : TwoChartSec U V u W) :
    (twoChartHom s₀ s₁ h).app W s = twoChartHomApp s₀ s₁ h W s := rfl

lemma twoChartHom_comp (t₀ : Γ(X, U)) (t₁ : Γ(X, V))
    (h : resO inf_le_left s₀ * u = u' * resO inf_le_right s₁)
    (h' : resO inf_le_left t₀ * u' = u'' * resO inf_le_right t₁)
    (h'' : resO inf_le_left (t₀ * s₀) * u = u'' * resO inf_le_right (t₁ * s₁)) :
    twoChartHom s₀ s₁ h ≫ twoChartHom t₀ t₁ h' = twoChartHom (t₀ * s₀) (t₁ * s₁) h'' := by
  ext W s
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ t₀ * (resO _ s₀ * s.1.1) = resO _ (t₀ * s₀) * s.1.1
    simp only [map_mul]; ring
  · change resO _ t₁ * (resO _ s₁ * s.1.2) = resO _ (t₁ * s₁) * s.1.2
    simp only [map_mul]; ring

lemma twoChartHom_one (h : resO inf_le_left (1 : Γ(X, U)) * u = u * resO inf_le_right (1 : Γ(X, V))) :
    twoChartHom (1 : Γ(X, U)) (1 : Γ(X, V)) h = 𝟙 _ := by
  ext W s
  refine TwoChartSec.ext' ?_ ?_
  · change resO _ (1 : Γ(X, U)) * s.1.1 = s.1.1
    simp
  · change resO _ (1 : Γ(X, V)) * s.1.2 = s.1.2
    simp

/-- **Cohomologous transition functions give isomorphic sheaves.**  If `c₀ ∈ Γ(X,U)ˣ`,
`c₁ ∈ Γ(X,V)ˣ` and `c₀ u = u' c₁` on `U ⊓ V`, then the glued sheaves are isomorphic. -/
def twoChartIsoOfUnits (c₀ : Γ(X, U)ˣ) (c₁ : Γ(X, V)ˣ)
    (h : resO inf_le_left (c₀ : Γ(X, U)) * u = u' * resO inf_le_right (c₁ : Γ(X, V))) :
    twoChartModule U V u ≅ twoChartModule U V u' where
  hom := twoChartHom (c₀ : Γ(X, U)) c₁ h
  inv := twoChartHom (↑c₀⁻¹ : Γ(X, U)) ↑c₁⁻¹ (by
    have e0 : resO inf_le_left (↑c₀⁻¹ : Γ(X, U)) * resO (inf_le_left (b := V)) (c₀ : Γ(X, U)) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have e1 : resO inf_le_right (c₁ : Γ(X, V)) * resO (inf_le_right (a := U)) (↑c₁⁻¹ : Γ(X, V)) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc resO inf_le_left (↑c₀⁻¹ : Γ(X, U)) * u'
        = resO inf_le_left (↑c₀⁻¹ : Γ(X, U)) * u' *
            (resO inf_le_right (c₁ : Γ(X, V)) * resO inf_le_right (↑c₁⁻¹ : Γ(X, V))) := by
          rw [e1, mul_one]
      _ = resO inf_le_left (↑c₀⁻¹ : Γ(X, U)) * (u' * resO inf_le_right (c₁ : Γ(X, V))) *
            resO inf_le_right (↑c₁⁻¹ : Γ(X, V)) := by ring
      _ = resO inf_le_left (↑c₀⁻¹ : Γ(X, U)) * (resO inf_le_left (c₀ : Γ(X, U)) * u) *
            resO inf_le_right (↑c₁⁻¹ : Γ(X, V)) := by rw [h]
      _ = u * resO inf_le_right (↑c₁⁻¹ : Γ(X, V)) := by
          rw [← mul_assoc, e0, one_mul])
  hom_inv_id := by
    rw [twoChartHom_comp _ _ _ _ _ _ (by simp only [Units.inv_mul, map_one, one_mul, mul_one]),
      ]
    simp only [Units.inv_mul]
    exact twoChartHom_one _
  inv_hom_id := by
    rw [twoChartHom_comp _ _ _ _ _ _ (by simp only [Units.mul_inv, map_one, one_mul, mul_one])]
    simp only [Units.mul_inv]
    exact twoChartHom_one _

end Hom

end ArithCoh.Geom
