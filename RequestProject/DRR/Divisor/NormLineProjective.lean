module

public import RequestProject.DRR.Divisor.NormLine
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat

/-!
# CUBE-H3 (b): the finite-flat norm line is an actual line

Let `D` be an effective relative Cartier divisor finite flat over `S = Spec R`, `R` a Dedekind
domain, and `L` a line bundle on `D`.

* `baseSec_mul_eq_zero`: on an affine open `V ⊆ D`, a nonzero `r ∈ R` is a non-zero-divisor on
  `Γ(V, 𝒪_D)`, since `R → Γ(V, 𝒪_D)` is flat (`D` is flat over `S`).
* `sections_eq_zero_of_smul`: hence `r • s = 0` forces `s = 0` for `s ∈ Γ(D, L)`. Locally `L` has a
  frame, and the sections of `L` form a sheaf.
* `H0_isTorsionFree`, `H0_projective`: `H⁰(D, L)` is a torsion-free, hence (being finite) projective,
  `R`-module.
* **`normLineClass_eq_stClass`.** `normLineClass E L = St(H⁰(D, L)) · St(H⁰(D, 𝒪_D))⁻¹`, the class of
  the invertible `R`-module `Hom_R(det_R π_* 𝒪_D, det_R π_* L)`: both pushforwards are finite
  projective over `R`.

Both hypotheses on `D` over `S` are used here: finiteness for the finiteness of `H⁰`, flatness for
torsion-freeness.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.DRR.Divisor

variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p)

/-- **Flatness of the divisor over the base, on sections.** On an affine open `V` of `D`,
multiplication by the image of a nonzero `r ∈ R` is injective on `Γ(V, 𝒪_D)`. -/
theorem baseSec_mul_eq_zero (V : E.D.Opens) (hV : IsAffineOpen V) {r : R} (hr : r ≠ 0)
    (a : Γ(E.D, V)) (ha : baseSec (baseHom (E.ι ≫ p)) V r * a = 0) : a = 0 := by
  have hflat : RingHom.Flat ((E.ι ≫ p).appLE ⊤ V le_top).hom :=
    HasRingHomProperty.appLE @Flat (E.ι ≫ p) E.flat ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  let ψ : R →+* Γ(E.D, V) :=
    ((E.ι ≫ p).appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  have hψflat : ψ.Flat := RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv)) hflat
  have hψ : ψ r = baseSec (baseHom (E.ι ≫ p)) V r := rfl
  letI := ψ.toAlgebra
  haveI : Module.Flat R Γ(E.D, V) := hψflat
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := Γ(E.D, V)) (IsRegular.of_ne_zero hr)
  apply hreg
  change ψ r * a = ψ r * 0
  rw [hψ, ha, mul_zero]

/-- **Torsion-freeness of the sections of a line bundle on the divisor.** -/
theorem sections_eq_zero_of_smul (L : E.D.Modules) (hL : LocallyRankOne L) {r : R} (hr : r ≠ 0)
    (s : Γ(L, ⊤)) (hs : baseSec (baseHom (E.ι ≫ p)) ⊤ r • s = 0) : s = 0 := by
  have hframes := ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL
  choose U hxU hU using hframes
  have hbasis : ∀ x : E.D, ∃ V : E.D.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U x := by
    intro x
    obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp E.D.isBasis_affineOpens) (hxU x)
    exact ⟨V, hV, hxV, hVU⟩
  choose V hVaff hxV hVU using hbasis
  have hcov : (⊤ : E.D.Opens) ≤ ⨆ x, V x := fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩ V ⊤
    (fun x => homOfLE le_top) hcov s 0 (fun x => ?_)
  let t := (hU x).some
  rw [map_zero]
  apply (t.e (V x) (hVU x)).injective
  rw [map_zero]
  apply baseSec_mul_eq_zero E (V x) (hVaff x) hr
  have h1 : L.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op
      (baseSec (baseHom (E.ι ≫ p)) ⊤ r • s) = 0 := by
    rw [hs, map_zero]
  rw [Scheme.Modules.map_smul] at h1
  change resO le_top (baseSec (baseHom (E.ι ≫ p)) ⊤ r) • _ = 0 at h1
  rw [resO_baseSec] at h1
  rw [← smul_eq_mul, ← LinearEquiv.map_smul, h1, map_zero]

/-- `H⁰(D, L)` is a torsion-free `R`-module. -/
theorem H0_isTorsionFree (L : E.D.Modules) (hL : LocallyRankOne L) :
    Module.IsTorsionFree R (HR (baseHom (E.ι ≫ p)) L 0) := by
  refine ⟨fun r hr m₁ m₂ h => ?_⟩
  have hr0 : r ≠ 0 := hr.ne_zero
  have h' : r • (m₁ - m₂) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact h
  rw [← sub_eq_zero]
  apply (H0AddEquiv (modAb L) ⊤).injective
  rw [map_zero]
  apply sections_eq_zero_of_smul E L hL hr0
  have hsmul := H0AddEquiv_comp_mk₀ (⊤ : E.D.Opens) (m₁ - m₂ : (modAb L).H' 0 ⊤)
    (baseAct (baseHom (E.ι ≫ p)) L r)
  rw [baseAct_app] at hsmul
  rw [← hsmul]
  change H0AddEquiv (modAb L) ⊤ (r • (m₁ - m₂)) = 0
  rw [h', map_zero]

variable [IsDedekindDomain R]

/-- **`H⁰(D, L)` is a finite projective `R`-module** for a line bundle `L` on a divisor finite flat
over `S`, once it is finite. -/
theorem H0_projective (L : E.D.Modules) (hL : LocallyRankOne L)
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0)] :
    Module.Projective R (HR (baseHom (E.ι ≫ p)) L 0) := by
  haveI := H0_isTorsionFree E L hL
  exact projective_of_finite_torsionFree _

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The finite-flat norm line is an actual line.** For a line bundle `L` on `D`,
`normLineClass E L` is the quotient of the Steinitz classes of the finite projective `R`-modules
`H⁰(D, L)` and `H⁰(D, 𝒪_D)`. It is the class of the invertible module
`Hom_R(det_R H⁰(D, 𝒪_D), det_R H⁰(D, L))`. -/
theorem normLineClass_eq_stClass (L : E.D.Modules) (hL : LocallyRankOne L)
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0)]
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)] :
    normLineClass K E L = stClass R K (HR (baseHom (E.ι ≫ p)) L 0) *
      (stClass R K (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0))⁻¹ := by
  haveI := H0_projective E L hL
  haveI := H0_projective E _ (locallyRankOne_unit E.D)
  rw [normLineClass, modDet_of_projective, modDet_of_projective]

end ArithCoh.DRR.Divisor
