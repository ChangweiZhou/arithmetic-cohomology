import RequestProject.Deligne.ComplexFibreLocCyc
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# A06 M12: chart rings are finite over `k[x]` (valuative criterion)

`f : X → Spec k` universally closed and locally of finite type; `U` affine, `U ⊔ V = ⊤`,
`U ⊓ V ≤ W = D(y)`, `x y = 1` on `W`.
* `ev`, `ev_res`, `ev_comp`, `ev_SpecMap`: pulling sections back to `Spec R` as ring maps;
* `preimage_eq_top`: the lift `Spec R → X` (properness) of a valuative square for
  `Spec Γ(U) → 𝔸¹` lands in `U` (if the closed point lies in `V`, then `y` is a unit: `y · x = 1`
  with `x` integral);
* `existence`: the existence part of the valuative criterion for `Spec Γ(U) → 𝔸¹`;
* `finite_of_cover`: `Γ(U)` is finite over `k[x]` (universally closed + affine = integral; finite type).
-/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry Polynomial
open ArithCoh.Curves ArithCoh.Geom
universe u
namespace ArithCoh.Deligne.A06.CF

/-- Pulling sections back to `Spec R` along `h` when `h⁻¹ W = ⊤`, as a ring map `Γ(Y, W) → R`. -/
def ev {R : CommRingCat.{u}} {Y : Scheme.{u}} (h : Spec R ⟶ Y) (W : Y.Opens) (hW : h ⁻¹ᵁ W = ⊤) :
    Γ(Y, W) ⟶ R :=
  h.appLE W ⊤ hW.ge ≫ (Scheme.ΓSpecIso R).hom

variable {R K : CommRingCat.{u}} {Y Z : Scheme.{u}}

lemma ev_res (h : Spec R ⟶ Y) {W W' : Y.Opens} (hle : W' ≤ W) (hW : h ⁻¹ᵁ W = ⊤)
    (hW' : h ⁻¹ᵁ W' = ⊤) : Y.presheaf.map (homOfLE hle).op ≫ ev h W' hW' = ev h W hW := by
  unfold ev; rw [← Category.assoc, Scheme.Hom.map_appLE]

lemma ev_comp (h : Spec R ⟶ Y) (F : Y ⟶ Z) (W : Z.Opens) (hW : (h ≫ F) ⁻¹ᵁ W = ⊤) :
    ev (h ≫ F) W hW = F.app W ≫ ev h (F ⁻¹ᵁ W) hW := by
  unfold ev; rw [Scheme.Hom.comp_appLE]; rfl

lemma ev_SpecMap (ι : R ⟶ K) (h : Spec R ⟶ Y) (W : Y.Opens) (hW : h ⁻¹ᵁ W = ⊤)
    (hW' : (Spec.map ι ≫ h) ⁻¹ᵁ W = ⊤) : ev (Spec.map ι ≫ h) W hW' = ev h W hW ≫ ι := by
  rw [ev_comp]
  unfold ev
  have e1 : (Spec.map ι).appLE (h ⁻¹ᵁ W) ⊤ hW'.ge = (Spec R).presheaf.map (homOfLE hW.ge).op ≫
      (Spec.map ι).appLE ⊤ ⊤ le_top := (Scheme.Hom.map_appLE _ _ _).symm
  have e2 : (Spec.map ι).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso K).hom = (Scheme.ΓSpecIso R).hom ≫ ι :=
    Scheme.ΓSpecIso_naturality ι
  rw [e1, Category.assoc, e2, Scheme.Hom.appLE]
  simp only [Category.assoc]

lemma ev_congr {h h' : Spec R ⟶ Y} (e : h = h') (W : Y.Opens) (hW : h ⁻¹ᵁ W = ⊤)
    (hW' : h' ⁻¹ᵁ W = ⊤) : ev h W hW = ev h' W hW' := by subst e; rfl

lemma cancel_SpecMap {B : CommRingCat.{u}} (ι : R ⟶ K) (hι : Function.Injective ι.hom)
    {g₁ g₂ : Spec R ⟶ Spec B} (h : Spec.map ι ≫ g₁ = Spec.map ι ≫ g₂) : g₁ = g₂ := by
  obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
  obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h' := Spec.map_injective h
  congr 1
  ext b
  exact hι congr($h' b)

variable {X : Scheme.{u}} {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))

lemma fromSpec_comp {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Sec (baseHom f) U))) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1

section main
variable [UniversallyClosed f] {U V W : X.Opens} (hU : IsAffineOpen U) (hsup : U ⊔ V = ⊤)
  (hWU : W ≤ U) (hWV : W ≤ V) (hUVW : U ⊓ V ≤ W) (x : Γ(X, U)) (y : Γ(X, V))
  (hWy : X.basicOpen y = W) (hxy : resO hWU x * resO hWV y = 1)

include hsup hUVW hWy hxy in
/-- The core of the valuative criterion: the lift `l` of a valuative square lands in `U`. -/
theorem preimage_eq_top (φ : CommRingCat.of k[X] ⟶ Γ(X, U)) (hφ : φ Polynomial.X = x)
    (S : ValuativeCommSq (Spec.map φ)) (l : Spec (CommRingCat.of S.R) ⟶ X)
    (hl1 : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ l = S.i₁ ≫ hU.fromSpec) :
    l ⁻¹ᵁ U = ⊤ := by
  let ι : CommRingCat.of S.R ⟶ CommRingCat.of S.K := CommRingCat.ofHom (algebraMap S.R S.K)
  have hι : Function.Injective ι.hom := IsFractionRing.injective S.R S.K
  have hc : l (IsLocalRing.closedPoint S.R) ∈ U ⊔ V := hsup ▸ trivial
  rcases (TopologicalSpace.Opens.mem_sup.mp hc) with hcU | hcV
  · exact (IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ U)).mp hcU
  have hV : l ⁻¹ᵁ V = ⊤ := (IsLocalRing.closedPoint_mem_iff (l ⁻¹ᵁ V)).mp hcV
  have hgU : (Spec.map ι ≫ l) ⁻¹ᵁ U = ⊤ := by
    rw [hl1, Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  have hgV : (Spec.map ι ≫ l) ⁻¹ᵁ V = ⊤ := by
    rw [Scheme.Hom.comp_preimage, hV, Scheme.Hom.preimage_top]
  have hgW : (Spec.map ι ≫ l) ⁻¹ᵁ W = ⊤ :=
    top_le_iff.mp fun p _ => hUVW ⟨hgU.ge trivial, hgV.ge trivial⟩
  -- `x` pulled back to `Spec K` is the image of `s ∈ R`
  let t : Γ(Spec (CommRingCat.of k[X]), ⊤) := (Scheme.ΓSpecIso _).inv Polynomial.X
  let s : S.R := ev S.i₂ ⊤ rfl t
  have hxs : ev (Spec.map ι ≫ l) U hgU x = ι s := by
    rw [ev_congr hl1 U hgU (by rw [← hl1]; exact hgU), ev_comp, CommRingCat.comp_apply,
      IsAffineOpen.fromSpec_app_self_apply]
    have e1 := congr($(ev_res S.i₁ (le_top : hU.fromSpec ⁻¹ᵁ U ≤ ⊤) rfl
      (by rw [← Scheme.Hom.comp_preimage, ← hl1]; exact hgU)) ((Scheme.ΓSpecIso Γ(X, U)).inv x))
    rw [CommRingCat.comp_apply] at e1
    refine e1.trans ?_
    have e2 := congr($(Scheme.ΓSpecIso_inv_naturality φ) Polynomial.X)
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply, hφ] at e2
    rw [e2, ← CommRingCat.comp_apply]
    erw [← ev_comp S.i₁ (Spec.map φ) ⊤ rfl]
    rw [ev_congr S.commSq.w ⊤ rfl rfl, ev_SpecMap ι S.i₂ ⊤ rfl rfl]
    rfl
  have hprod : ev (Spec.map ι ≫ l) U hgU x * ev (Spec.map ι ≫ l) V hgV y = 1 := by
    have r1 := congr($(ev_res (Spec.map ι ≫ l) hWU hgU hgW) x)
    have r2 := congr($(ev_res (Spec.map ι ≫ l) hWV hgV hgW) y)
    rw [CommRingCat.comp_apply] at r1 r2
    rw [← r1, ← r2, ← map_mul]
    change ev (Spec.map ι ≫ l) W hgW (resO hWU x * resO hWV y) = 1
    rw [hxy, map_one]
  rw [hxs, ev_SpecMap ι l V hV hgV, CommRingCat.comp_apply, ← map_mul] at hprod
  have h1 : s * ev l V hV y = 1 := hι (by rw [hprod, map_one])
  have hu : IsUnit (l.appLE V ⊤ hV.ge y) := by
    have := (IsUnit.of_mul_eq_one_right s h1).map (Scheme.ΓSpecIso (CommRingCat.of S.R)).inv.hom
    unfold ev at this
    rwa [CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id,
      CommRingCat.id_apply] at this
  have hb := Scheme.basicOpen_appLE l ⊤ V hV.ge y
  rw [Scheme.basicOpen_of_isUnit _ hu, top_inf_eq, hWy] at hb
  exact top_le_iff.mp (hb.le.trans (Scheme.Hom.preimage_mono l hWU))

include hU hsup hUVW hWy hxy in
/-- **Valuative criterion for `x : U → 𝔸¹`**: a valuation-ring point of `X` (by properness) whose
generic point lies in `U` and along which `x` is integral lies in `U`. If it lies in `V`, then
`y · x = 1` with both factors integral, so `y` is a unit and the closed point lies in `D(y) ⊆ U`. -/
theorem existence (φ : CommRingCat.of k[X] ⟶ Γ(X, U)) (hφ : φ Polynomial.X = x)
    (hφk : ∀ c : k, φ (Polynomial.C c) = algebraMap k (Sec (baseHom f) U) c) :
    ValuativeCriterion.Existence (Spec.map φ) := by
  intro S
  have hf : ValuativeCriterion.Existence f := by
    have h := ‹UniversallyClosed f›; rw [UniversallyClosed.eq_valuativeCriterion] at h; exact h.1
  let ι : CommRingCat.of S.R ⟶ CommRingCat.of S.K := CommRingCat.ofHom (algebraMap S.R S.K)
  have hι : Function.Injective ι.hom := IsFractionRing.injective S.R S.K
  let C0 : CommRingCat.of k ⟶ CommRingCat.of k[X] := CommRingCat.ofHom Polynomial.C
  have hC : φ.hom.comp Polynomial.C = algebraMap k (Sec (baseHom f) U) := RingHom.ext hφk
  have hsq : (S.i₁ ≫ hU.fromSpec) ≫ f = Spec.map ι ≫ (S.i₂ ≫ Spec.map C0) := by
    rw [Category.assoc, fromSpec_comp f hU, ← reassoc_of% S.commSq.w, ← Spec.map_comp]
    congr 2
    exact congrArg CommRingCat.ofHom hC.symm
  obtain ⟨⟨l, hl1, -⟩⟩ := (hf ⟨S.R, S.K, S.i₁ ≫ hU.fromSpec, S.i₂ ≫ Spec.map C0, ⟨hsq⟩⟩).exists_lift
  have htop := preimage_eq_top hU hsup hWU hWV hUVW x y hWy hxy φ hφ S l hl1
  let l' : Spec (CommRingCat.of S.R) ⟶ Spec Γ(X, U) :=
    (Spec (CommRingCat.of S.R)).isoSpec.hom ≫ Spec.map (l.appLE U ⊤ htop.ge)
  have hl' : l' ≫ hU.fromSpec = l := by
    simp only [l', Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec l hU (isAffineOpen_top _) htop.ge,
      IsAffineOpen.fromSpec_top, Iso.hom_inv_id_assoc]
  have h1 : Spec.map ι ≫ l' = S.i₁ := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, hl']; exact hl1
  refine ⟨⟨⟨l', h1, ?_⟩⟩⟩
  apply cancel_SpecMap ι hι
  rw [← Category.assoc, h1]
  exact S.commSq.w
include hU hsup hUVW hWy hxy in
/-- **`Γ(U)` is finite over `k[x]`** when `X` is universally closed and locally of finite type
over `k`, `U ⊔ V = ⊤`, and `x y = 1` on `U ⊓ V = D(y)`: `Spec Γ(U) → 𝔸¹` satisfies the valuative
criterion, hence is integral, and it is of finite type. -/
theorem finite_of_cover [LocallyOfFiniteType f] :
    letI : Algebra k[X] (Sec (baseHom f) U) := (eval₂RingHom (baseSecHom (baseHom f) U) x).toAlgebra
    Module.Finite k[X] (Sec (baseHom f) U) := by
  letI : Algebra k[X] (Sec (baseHom f) U) := (eval₂RingHom (baseSecHom (baseHom f) U) x).toAlgebra
  haveI : IsScalarTower k k[X] (Sec (baseHom f) U) := IsScalarTower.of_algebraMap_eq fun r => by
    change baseSecHom (baseHom f) U r = eval₂ (baseSecHom (baseHom f) U) x (Polynomial.C r)
    rw [eval₂_C]
  let φ : CommRingCat.of k[X] ⟶ Γ(X, U) := CommRingCat.ofHom (algebraMap k[X] (Sec (baseHom f) U))
  have hφ : φ Polynomial.X = x := eval₂_X _ _
  have hφk : ∀ c, φ (Polynomial.C c) = algebraMap k (Sec (baseHom f) U) c := fun c =>
    (IsScalarTower.algebraMap_apply k k[X] (Sec (baseHom f) U) c).symm
  haveI : UniversallyClosed (Spec.map φ) := UniversallyClosed.of_valuativeCriterion _
    (existence f hU hsup hWU hWV hUVW x y hWy hxy φ hφ hφk)
  have hint : φ.hom.IsIntegral := IsIntegralHom.SpecMap_iff.mp
    (IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩)
  haveI : Algebra.IsIntegral k[X] (Sec (baseHom f) U) := ⟨hint⟩
  haveI : Algebra.FiniteType k (Sec (baseHom f) U) := by
    have H : (f.appLE ⊤ U (by simp)).hom.FiniteType :=
      HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
        (by simp)
    have : (algebraMap k (Sec (baseHom f) U)).FiniteType := by
      change (baseSecHom (baseHom f) U).FiniteType
      rw [LC.algebraMap_sec_eq f]
      exact H.comp (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
    exact RingHom.finiteType_algebraMap.mp this
  haveI : Algebra.FiniteType k[X] (Sec (baseHom f) U) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  exact Algebra.IsIntegral.finite

end main

end ArithCoh.Deligne.A06.CF
