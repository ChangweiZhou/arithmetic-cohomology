import RequestProject.Deligne.ComplexFibreTraceDualChart
import RequestProject.Reuse.AnthropicKaehlerAffineSections

/-!
# A06 M5: FRR's statement from `omegaAdj ≅ Ω_{X_σ/ℂ}` and Kähler differentials of chart rings

This removes the sheaf `omegaAdj` from the open input of M4 (`ComplexFibreTraceDualChart`).
Given an isomorphism `e : complexLine (omegaAdj C) ≅ Ω_{X_σ/ℂ}` (FRR has it as
`omegaAdjKaehlerIso C σ hSmooth`), the remaining duality input is pure commutative algebra on
the chart rings: `KaehlerTraceChart C σ Ch`, i.e. ℂ-linear isomorphisms
`Ω_{Γ(W)/ℂ} ≃ Hom_{ℂ[x]}(Γ(W), ω_{ℙ¹})` for `W = U, V, U ⊓ V`, compatible on generators
`b • da ↦ ρ(b) • d(ρ a)`.

**Proved.**
* `isoRSec`, `isoRSec_sres`: an isomorphism of `𝒪_X`-modules gives base-linear section
  isomorphisms commuting with restriction;
* `affineKaehlerRSec`, `affineKaehlerRSec_sres`: `Ω_{Γ(W)/k} ≃ₗ[k] Γ(W, Ω_{X/k})` on an affine
  open, compatible with restriction on `b • da`;
* `kaehler_addHom_ext`: additive maps out of `Ω_{A/k}` are determined on `b • da`;
* `KaehlerTraceChart.toTraceDualChart`, hence
  `arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart` (FRR's exact statement).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.Geom NumberField Polynomial LaurentPolynomial
open ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

namespace ArithCoh.Deligne.A06
universe u

section transport
variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- Sections transported along an isomorphism of `𝒪_X`-modules, `R`-linearly. -/
def isoRSec {L M : X.Modules} (e : L ≅ M) (W : X.Opens) :
    RSec (baseAction φ L) W ≃ₗ[R] RSec (baseAction φ M) W where
  toFun s := e.hom.app W s
  invFun s := e.inv.app W s
  map_add' s t := map_add (e.hom.app W).hom s t
  map_smul' r s := Scheme.Modules.Hom.app_smul e.hom (baseSec φ W r) s
  left_inv s := by
    change (e.hom.app W ≫ e.inv.app W) s = s
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id]; rfl
  right_inv s := by
    change (e.inv.app W ≫ e.hom.app W) s = s
    rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id]; rfl

lemma isoRSec_sres {L M : X.Modules} (e : L ≅ M) {W W' : X.Opens} (h : W' ≤ W)
    (s : (modAb L).val.obj (op W)) :
    isoRSec φ e W' (sres (modAb L) h s) = sres (modAb M) h (isoRSec φ e W s) := by
  have hn := congrArg (fun g => g s) (e.hom.mapPresheaf.naturality (homOfLE h).op)
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at hn
  change e.hom.app W' (L.presheaf.map (homOfLE h).op s) =
    M.presheaf.map (homOfLE h).op (e.hom.app W s)
  exact hn

end transport

section kaehler
variable {X : Scheme.{u}} {R : Type u} [Field R] (f : X ⟶ Spec (CommRingCat.of R))

/-- **Kähler sections on an affine open, `R`-linearly**: `Ω_{Γ(W)/R} ≃ Γ(W, Ω_{X/R})`. -/
def affineKaehlerRSec {W : X.Opens} (hW : IsAffineOpen W) :
    KaehlerDifferential R (Sec (baseHom f) W) ≃ₗ[R] RSec (baseAction (baseHom f) f.kaehler) W :=
  LinearEquiv.ofBijective
    ({ toFun := fun w => f.kaehlerToSections W w
       map_add' := f.kaehlerToSections_add W
       map_smul' := fun (r : R) (w : KaehlerDifferential R (Sec (baseHom f) W)) => by
        change f.kaehlerToSections W (r • w) = baseSec (baseHom f) W r • f.kaehlerToSections W w
        rw [← algebraMap_smul (Sec (baseHom f) W) r w]
        exact (f.kaehlerToSectionsₗ W).map_smul (baseSec (baseHom f) W r) w } :
      KaehlerDifferential R (Sec (baseHom f) W) →ₗ[R] RSec (baseAction (baseHom f) f.kaehler) W)
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hW)

lemma affineKaehlerRSec_apply {W : X.Opens} (hW : IsAffineOpen W) (w : KaehlerDifferential R (Sec (baseHom f) W)) :
    affineKaehlerRSec f hW w = f.kaehlerToSections W w := rfl

/-- Restriction of `b • da`. -/
lemma affineKaehlerRSec_sres {W W' : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W)
    (b a : Sec (baseHom f) W) :
    sres (modAb f.kaehler) h (affineKaehlerRSec f hW (b • KaehlerDifferential.D R (Sec (baseHom f) W) a)) =
      affineKaehlerRSec f hW' ((show Sec (baseHom f) W' from resO h b) •
        KaehlerDifferential.D R (Sec (baseHom f) W') (show Sec (baseHom f) W' from resO h a)) := by
  rw [affineKaehlerRSec_apply, affineKaehlerRSec_apply]
  refine (AnthropicKaehlerAffineSections.res_toSh f h _).trans ?_
  congr 1
  change (f.kaehlerPresheaf.map (homOfLE h).op).hom (b • CommRingCat.KaehlerDifferential.d a) = _
  rw [PresheafOfModules.map_smul]
  congr 1
  exact PresheafOfModules.DifferentialsConstruction.relativeDifferentials'_map_d _ _ _

end kaehler

/-- Additive maps out of `Ω_{A/k}` agreeing on all `b • da` agree. -/
lemma kaehler_addHom_ext {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M]
    (F G : KaehlerDifferential k A →+ M)
    (h : ∀ b a : A, F (b • KaehlerDifferential.D k A a) = G (b • KaehlerDifferential.D k A a)) :
    F = G := by
  ext ω
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  suffices H : ∀ b : A, F (b • ω) = G (b • ω) by simpa using H 1
  induction hω using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact fun b => h b a
  | zero => intro b; simp
  | add x y _ _ hx hy => intro b; rw [smul_add, map_add, map_add, hx, hy]
  | smul c x _ hx => intro b; rw [smul_smul]; exact hx _

section chart
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "Lω" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
local notation "fσ" => complexFibreMap C.toProjectiveFlatRelativeCurve σ
local notation "φσ" => baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)

variable (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]

/-- **The fundamental local isomorphism for Kähler differentials of the chart rings** (input,
pure commutative algebra): `Ω_{Γ(W)/ℂ} ≅ Hom_{ℂ[x]}(Γ(W), ω_{ℙ¹})` for `W = U, V, U ⊓ V`,
compatible with `b • da ↦ ρ(b) • d(ρ a)`. -/
structure KaehlerTraceChart where
  b0 : KaehlerDifferential ℂ Ch.A0 ≃ₗ[ℂ] trD (R := ℂ) Ch.cover.x0
  b1 : KaehlerDifferential ℂ Ch.A1 ≃ₗ[ℂ] trD (R := ℂ) Ch.cover.y1
  b01 : KaehlerDifferential ℂ Ch.A01 ≃ₗ[ℂ] TDH.hom01 Ch.cover
  h0 : ∀ (b a : Ch.A0) (c : Ch.cover.A0),
    (b01 (Ch.ρ0 b • KaehlerDifferential.D ℂ Ch.A01 (Ch.ρ0 a))).1 (Ch.cover.ρ0 c) =
      toLaurent ((b0 (b • KaehlerDifferential.D ℂ Ch.A0 a)).1 c)
  h1 : ∀ (b a : Ch.A1) (c : Ch.cover.A1),
    (b01 (Ch.ρ1 b • KaehlerDifferential.D ℂ Ch.A01 (Ch.ρ1 a))).1 (Ch.cover.ρ1 c) =
      T (-2) * invert (toLaurent ((b1 (b • KaehlerDifferential.D ℂ Ch.A1 a)).1 c))

variable {C σ Ch}

lemma SchemeP1Chart.aff01 {X : Scheme} {k : Type} [Field k] {φ : k →+* Γ(X, ⊤)}
    (Ch : SchemeP1Chart φ) : IsAffineOpen (Ch.U ⊓ Ch.V) := by
  rw [Ch.infx]; exact Ch.affU.basicOpen Ch.x

/-- **`ComplexFibreTraceDualChart` from `omegaAdj ≅ Ω` and the Kähler trace chart.** -/
def KaehlerTraceChart.toTraceDualChart (e : Lω ≅ (fσ).kaehler) (KT : KaehlerTraceChart C σ Ch) :
    ComplexFibreTraceDualChart C σ Ch where
  a0 := (isoRSec φσ e Ch.U).trans ((affineKaehlerRSec fσ Ch.affU).symm.trans KT.b0)
  a1 := (isoRSec φσ e Ch.V).trans ((affineKaehlerRSec fσ Ch.affV).symm.trans KT.b1)
  a01 := (isoRSec φσ e _).trans ((affineKaehlerRSec fσ Ch.aff01).symm.trans KT.b01)
  h0 s c := by
    change (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm (isoRSec φσ e _ (sres (modAb Lω) inf_le_left s)))).1
        (Ch.cover.ρ0 c) = toLaurent ((KT.b0 ((affineKaehlerRSec fσ Ch.affU).symm (isoRSec φσ e Ch.U s))).1 c)
    rw [isoRSec_sres]
    obtain ⟨ω, hω⟩ := (affineKaehlerRSec fσ Ch.affU).surjective (isoRSec φσ e Ch.U s)
    rw [← hω, LinearEquiv.symm_apply_apply]
    let F : KaehlerDifferential ℂ Ch.A0 →+ ℂ[T;T⁻¹] := AddMonoidHom.mk'
      (fun ω => (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm
        (sres (modAb (fσ).kaehler) inf_le_left (affineKaehlerRSec fσ Ch.affU ω)))).1 (Ch.cover.ρ0 c))
      (fun x y => by simp only [map_add, Submodule.coe_add, LinearMap.add_apply])
    let G : KaehlerDifferential ℂ Ch.A0 →+ ℂ[T;T⁻¹] := AddMonoidHom.mk'
      (fun ω => toLaurent ((KT.b0 ω).1 c))
      (fun x y => by simp only [map_add, Submodule.coe_add, LinearMap.add_apply])
    have hFG : F = G := kaehler_addHom_ext F G fun b a => by
      change (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm
        (sres (modAb (fσ).kaehler) inf_le_left (affineKaehlerRSec fσ Ch.affU _)))).1 (Ch.cover.ρ0 c) = _
      erw [affineKaehlerRSec_sres fσ Ch.affU Ch.aff01 (inf_le_left : Ch.U ⊓ Ch.V ≤ Ch.U) b a,
        LinearEquiv.symm_apply_apply]
      exact KT.h0 b a c
    exact DFunLike.congr_fun hFG ω
  h1 s c := by
    change (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm (isoRSec φσ e _ (sres (modAb Lω) inf_le_right s)))).1
        (Ch.cover.ρ1 c) =
      T (-2) * invert (toLaurent ((KT.b1 ((affineKaehlerRSec fσ Ch.affV).symm (isoRSec φσ e Ch.V s))).1 c))
    rw [isoRSec_sres]
    obtain ⟨ω, hω⟩ := (affineKaehlerRSec fσ Ch.affV).surjective (isoRSec φσ e Ch.V s)
    rw [← hω, LinearEquiv.symm_apply_apply]
    let F : KaehlerDifferential ℂ Ch.A1 →+ ℂ[T;T⁻¹] := AddMonoidHom.mk'
      (fun ω => (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm
        (sres (modAb (fσ).kaehler) inf_le_right (affineKaehlerRSec fσ Ch.affV ω)))).1 (Ch.cover.ρ1 c))
      (fun x y => by simp only [map_add, Submodule.coe_add, LinearMap.add_apply])
    let G : KaehlerDifferential ℂ Ch.A1 →+ ℂ[T;T⁻¹] := AddMonoidHom.mk'
      (fun ω => T (-2) * invert (toLaurent ((KT.b1 ω).1 c)))
      (fun x y => by simp only [map_add, Submodule.coe_add, LinearMap.add_apply, mul_add])
    have hFG : F = G := kaehler_addHom_ext F G fun b a => by
      change (KT.b01 ((affineKaehlerRSec fσ Ch.aff01).symm
        (sres (modAb (fσ).kaehler) inf_le_right (affineKaehlerRSec fσ Ch.affV _)))).1 (Ch.cover.ρ1 c) = _
      erw [affineKaehlerRSec_sres fσ Ch.affV Ch.aff01 (inf_le_right : Ch.U ⊓ Ch.V ≤ Ch.V) b a,
        LinearEquiv.symm_apply_apply]
      exact KT.h1 b a c
    exact DFunLike.congr_fun hFG ω

/-- **FRR's statement from `omegaAdj ≅ Ω_{X_σ/ℂ}`, a ring chart, and the Kähler trace chart.**
FRR supplies `e` as `omegaAdjKaehlerIso C σ hSmooth`. -/
theorem arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart (e : Lω ≅ (fσ).kaehler)
    (KT : KaehlerTraceChart C σ Ch) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_traceDualChart (KT.toTraceDualChart e)

end chart

end ArithCoh.Deligne.A06
