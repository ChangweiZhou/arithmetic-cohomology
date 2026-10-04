module

public import RequestProject.DRR.Divisor.Insertion
public import RequestProject.PNCohomology.TwistResolution
public import RequestProject.ClosedImmersion.OpenRestriction

/-!
# CUBE-H3: the cross-effect of `λ` at a divisor is the finite-flat norm line

Let `D ⊂ X` be an effective relative Cartier divisor finite flat over `S = Spec R`
(`RelEffCartierDivisor p`), and `N` a line bundle on `X`. Write `𝒪(-D) := ker(𝒪_X ⟶ ι_* ι^* 𝒪_X)`,
which is the ideal sheaf of `D` (`twistDownUnitIso`), and `N(-D) := ker(N ⟶ ι_* ι^* N)`.

* `normLineClass E L = Det_R H⁰(D, L) · (Det_R H⁰(D, 𝒪_D))⁻¹ ∈ Pic R`, the class of the norm
  `N_{D/S}(L) = Hom_R(det_R π_* 𝒪_D, det_R π_* L)` of an `𝒪_D`-module along the finite flat
  `π : D ⟶ S`. Since `D` is affine, `π_*` is `H⁰(D, -)`.
* `crossEffect K E N = λ(N(-D)) · λ(N)⁻¹ · λ(𝒪(-D))⁻¹ · λ(𝒪_X)`: the cross-effect of `λ` at
  `(𝒪(-D), N)`, with `N(-D)` standing in for `𝒪(-D) ⊗ N`.
* **`crossEffect_eq_normLine` (CUBE-H3).** `crossEffect K E N = (normLineClass E (N|_D))⁻¹`, that is
  `⟨𝒪(-D), N⟩ = N_{D/S}(N|_D)⁻¹` at class level. It is the divisor insertion of `CUBE-H2` for `N` and
  for `𝒪_X`, with `ι^* 𝒪_X ≅ 𝒪_D`.

This is CUBE-H, not full CUBE. The identification `N(-D) ≅ 𝒪(-D) ⊗ N` and the extension from
effective divisors to arbitrary line bundles are not made here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

/-- `𝒪_X` is a line bundle. -/
theorem locallyRankOne_unit (X : Scheme.{0}) :
    LocallyRankOne (SheafOfModules.unit X.ringCatSheaf) :=
  fun _ => ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι⟩⟩

/-- `ι^* 𝒪_X ≅ 𝒪_D`, the canonical comparison of the actual pullback of the structure module. -/
def pullbackUnitIso' {X D : Scheme.{0}} (ι : D ⟶ X) :
    (Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit D.ringCatSheaf :=
  asIso (C := D.Modules) (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom)

/-- **`𝒪(-D)` is the ideal sheaf of `D`.** The kernel of `𝒪_X ⟶ ι_* ι^* 𝒪_X` is the kernel of
`𝒪_X ⟶ ι_* 𝒪_D`. -/
def twistDownUnitIso {X D : Scheme.{0}} (ι : D ⟶ X) :
    twistDown ι (SheafOfModules.unit X.ringCatSheaf) ≅ immersionIdealSheaf ι :=
  (kernelCompMono ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (SheafOfModules.unit X.ringCatSheaf))
    ((Scheme.Modules.pushforward ι).map (pullbackUnitIso' ι).hom)).symm ≪≫
    kernelIsoOfEq (unit_app_unit_comp ι)

section ClassLevel

variable {R : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type) [Field K]
  [Algebra R K] [IsFractionRing R K] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p)

omit [IsDomain R] [IsDedekindDomain R] in
/-- **`𝒪(-D)` is a line bundle**: the ideal sheaf of an effective Cartier divisor. -/
theorem locallyRankOne_twistDownUnit :
    LocallyRankOne (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) :=
  locallyRankOne_of_iso (twistDownUnitIso E.ι) E.cartier

/-- **The finite-flat norm line class** of an `𝒪_D`-module `L`:
`N_{D/S}(L) = Det_R H⁰(D, L) · (Det_R H⁰(D, 𝒪_D))⁻¹ ∈ Pic R`. -/
def normLineClass (L : E.D.Modules) [Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0)]
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)] :
    CommRing.Pic R :=
  modDet K (HR (baseHom (E.ι ≫ p)) L 0) *
    (modDet K (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0))⁻¹

/-- The norm line of `𝒪_D` is trivial. -/
theorem normLineClass_unit
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)] :
    normLineClass K E (SheafOfModules.unit E.D.ringCatSheaf) = 1 :=
  mul_inv_cancel _

/-- The norm line class only depends on `L` up to isomorphism. -/
theorem normLineClass_congr {L L' : E.D.Modules} (e : L ≅ L')
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0)] [Module.Finite R (HR (baseHom (E.ι ≫ p)) L' 0)]
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)] :
    normLineClass K E L = normLineClass K E L' := by
  rw [normLineClass, normLineClass,
    modDet_congr K (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom (E.ι ≫ p)) e 0)]

/-- `H⁰(D, 𝒪_D)` is a finite `R`-module once `H⁰(X, 𝒪_X)` and `H¹(X, 𝒪(-D))` are. -/
theorem finite_unit_H0
    [Module.Finite R (HR (baseHom p) (SheafOfModules.unit X.ringCatSheaf) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) 1)] :
    Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0) := by
  haveI := finite_restrict_H0 E _ (locallyRankOne_unit X)
  exact Module.Finite.equiv
    (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom (E.ι ≫ p)) (pullbackUnitIso' E.ι) 0)

/-- **The cross-effect of `λ` at `(𝒪(-D), N)`**, with `N(-D)` in place of `𝒪(-D) ⊗ N`:
`λ(N(-D)) · λ(N)⁻¹ · λ(𝒪(-D))⁻¹ · λ(𝒪_X) ∈ Pic R`. -/
def crossEffect (N : X.Modules)
    [Module.Finite R (HR (baseHom p) N 0)] [Module.Finite R (HR (baseHom p) N 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1)]
    [Module.Finite R (HR (baseHom p) (SheafOfModules.unit X.ringCatSheaf) 0)]
    [Module.Finite R (HR (baseHom p) (SheafOfModules.unit X.ringCatSheaf) 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) 1)] :
    CommRing.Pic R :=
  lambdaClass K p (twistDown E.ι N) * (lambdaClass K p N)⁻¹ *
    (lambdaClass K p (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)))⁻¹ *
    lambdaClass K p (SheafOfModules.unit X.ringCatSheaf)

lemma cross_aux {G : Type*} [CommGroup G] (m a l b : G) :
    m * (m * a)⁻¹ * l⁻¹ * (l * b) = (a * b⁻¹)⁻¹ := by
  rw [mul_assoc (m * (m * a)⁻¹), mul_inv m a, mul_inv_cancel_left, inv_mul_cancel_left, mul_inv,
    inv_inv]

/-- **CUBE-H3. The cross-effect is the finite-flat norm line.** For an effective relative
Cartier divisor `D` finite flat over `S = Spec R` and a line bundle `N` on `X`, with finite `H⁰`,
`H¹` for `N`, `N(-D)`, `𝒪_X`, `𝒪(-D)`:

`λ(N(-D)) · λ(N)⁻¹ · λ(𝒪(-D))⁻¹ · λ(𝒪_X) = N_{D/S}(N|_D)⁻¹` in `Pic R`. -/
theorem crossEffect_eq_normLine (N : X.Modules) (hN : LocallyRankOne N)
    [Module.Finite R (HR (baseHom p) N 0)] [Module.Finite R (HR (baseHom p) N 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1)]
    [Module.Finite R (HR (baseHom p) (SheafOfModules.unit X.ringCatSheaf) 0)]
    [Module.Finite R (HR (baseHom p) (SheafOfModules.unit X.ringCatSheaf) 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι (SheafOfModules.unit X.ringCatSheaf)) 1)] :
    haveI := finite_restrict_H0 E N hN
    haveI := finite_unit_H0 E
    crossEffect K E N = (normLineClass K E ((Scheme.Modules.pullback E.ι).obj N))⁻¹ := by
  haveI := finite_restrict_H0 E N hN
  haveI := finite_restrict_H0 E _ (locallyRankOne_unit X)
  haveI := finite_unit_H0 E
  have hN' := lambdaClass_insertion K E N hN
  have hO := lambdaClass_insertion K E _ (locallyRankOne_unit X)
  rw [modDet_congr K
    (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom (E.ι ≫ p)) (pullbackUnitIso' E.ι) 0)] at hO
  rw [crossEffect, normLineClass, hN', hO]
  exact cross_aux _ _ _ _

end ClassLevel

end ArithCoh.DRR.Divisor
