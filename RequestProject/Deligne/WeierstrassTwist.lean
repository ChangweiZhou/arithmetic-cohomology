import RequestProject.Deligne.SerreData
import RequestProject.Deligne.TwoTermModel
import RequestProject.Mumford.UniversalWeierstrass.LambdaN
import RequestProject.Mumford.UniversalWeierstrass.LambdaNeg

/-!
# The UniversalWeierstrass models of `𝒪(±n·O)` in the Deligne framework (D4c-2)

Over any nontrivial commutative ring `k`. The UniversalWeierstrass development (`TwistN.lean`,
`LambdaN.lean`, `LambdaNeg.lean`) already has, for the cover `{D₊Y, D₊Z}`:
* the Čech complexes `dN W n : O(D₊Z) × I_O^{-n} → O(D₊Y ∩ D₊Z)` of `𝒪(n·O)`;
* the Čech complexes `dNeg W m : O(D₊Z) × Fil(−m) → O(D₊Y ∩ D₊Z)` of `𝒪(−m·O)`;
* their free cohomology `H0N`, `H1N`, `H0Neg`, `H1Neg`;
* the determinant lines `lam W n` and `lamNeg W m`, written as
  `DetLine = Hom(det^∨ H⁰, det^∨ H¹)`.

This file reuses them; it writes no new models.

* **`detLineEquiv`** (any ring, finite projective modules): `Hom(det^∨ F, det^∨ E) ≃ Hom(det E,
  det F) = detCx F E`. The old `DetLine` is Deligne's determinant of the two-term complex
  `F → E` (top forms are duals of exterior powers, followed by transposition).
* **Two-chart form.** `dN` and `dNeg` are D4b-1's `cech2`, with `D₊Y` as the first chart
  (`cechN`, `cechNeg`).
* **Models.** `cohSec` is a section of `C¹ → H¹`, which exists because `H¹` is projective. D1c's
  `cohModel_isQIso` then makes `H⁰ →0 H¹` a perfect model (`modelN_isQIso`,
  `modelNeg_isQIso`).
* **`lamEquiv`, `lamNegEquiv`**: the old `λ(𝒪(±n·O))` is canonically Deligne's
  `det RΓ(𝒪(±n·O))`. **`lamModelIso`**, **`lamNegModelIso`**: for **any** perfect model of the
  Čech complex, D1c's `modelIso` identifies its determinant with the old line.
* **`lam0EquivDeligne`** (renamed from `lam0Equiv` on 2026-10-30, since `LambdaCompare.lean`
  declares `ArithCoh.UniversalWeierstrass.lam0Equiv : lam W 0 ≃ lambdaO W`): for `n = 0`, the
  old `lam W 0` is the line `detCx H⁰ H¹` of D4b-2b's
  `weierstrassData`, compared through the complex isomorphism `O(D₊Y) ≅ I_O^0` (`yEquivMtw`).
  So the λ(𝒪) on which `SerreData.det (weierstrassData W)` acts is the old `λ(𝒪)`.

**Reuse.** UniversalWeierstrass (`dN`, `dNeg`, `H0N`, `H1N`, `H0Neg`, `H1Neg`, `lam`, `lamNeg`,
bases, `yEquivMtw`); D1b/D1c (`isQIso_of_iso`, `cohModel_isQIso`, `modelIso`, `IsQIso.comp`);
D4b-2 (`transposeEquiv`); D4b-2b (`w_model_isQIso`); Mathlib
(`exteriorPower.alternatingMapLinearEquiv`).
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

/-! ### `DetLine` is `detCx` -/

section Compare

variable {B : Type*} [CommRing B] (E F : Type*) [AddCommGroup E] [Module B E] [AddCommGroup F]
  [Module B F] [Module.Finite B E] [Module.Projective B E] [Module.Finite B F]
  [Module.Projective B F]

/-- **The old determinant line is Deligne's**:
`Hom(det^∨ F, det^∨ E) ≃ Hom(det E, det F) = detCx F E`. -/
def detLineEquiv (p q : ℕ) :
    (ArithCoh.Infrastructure.TopForms B F p →ₗ[B] ArithCoh.Infrastructure.TopForms B E q) ≃ₗ[B]
      detCx (R := B) F E p q :=
  (LinearEquiv.arrowCongr (exteriorPower.alternatingMapLinearEquiv (R := B) (M := F) (n := p)
      (N := B)) (exteriorPower.alternatingMapLinearEquiv (R := B) (M := E) (n := q) (N := B))).trans
    (transposeEquiv (R := B) (L0 := ⋀[B]^p F) (L1 := ⋀[B]^q E)).symm

end Compare

/-! ### A section of `C¹ → H¹` -/

section Sec

variable {k : Type*} [CommRing k] {C0 C1 : Type*} [AddCommGroup C0] [Module k C0]
  [AddCommGroup C1] [Module k C1] (dC : C0 →ₗ[k] C1) [Module.Projective k (C1 ⧸ LinearMap.range dC)]

/-- A section `H¹ → C¹` of the quotient, for projective `H¹`. -/
def cohSec : (C1 ⧸ LinearMap.range dC) →ₗ[k] C1 :=
  (Module.projective_lifting_property (LinearMap.range dC).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)).choose

lemma cohSec_spec : (LinearMap.range dC).mkQ ∘ₗ cohSec dC = LinearMap.id :=
  (Module.projective_lifting_property (LinearMap.range dC).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)).choose_spec

end Sec

end ArithCoh.Deligne

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Deligne

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### `𝒪(n·O)` -/

/-- The Čech complex of `𝒪(n·O)` in two-chart form: `(h, f) ↦ f| − h`. -/
abbrev cechN (n : ℕ) : Mtw W n × ZRing W →ₗ[k] OvRing W :=
  cech2 (Mtw W n).subtype (resZ W).toLinearMap

lemma cechN_prodComm (n : ℕ) :
    (LinearEquiv.refl k (OvRing W)).toLinearMap ∘ₗ dN W n =
      cechN W n ∘ₗ (LinearEquiv.prodComm k (ZRing W) (Mtw W n)).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, h⟩ := x
  simp [cech2]

/-- **The cohomology model of `𝒪(n·O)`**, `H⁰ →0 H¹`, in two-chart form. -/
theorem modelN_isQIso (n : ℕ) :
    IsQIso (0 : H0N W n →ₗ[k] H1N W n) (cechN W n)
      ((LinearEquiv.prodComm k (ZRing W) (Mtw W n)).toLinearMap ∘ₗ (H0N W n).subtype)
      ((LinearEquiv.refl k (OvRing W)).toLinearMap ∘ₗ cohSec (dN W n)) :=
  (cohModel_isQIso (dN W n) _ (cohSec_spec _)).comp
    (isQIso_of_iso _ _ (cechN_prodComm W n))

lemma hasRank_H0N (n : ℕ) : HasRank (R := k) (H0N W n) (finrank k (H0N W n)) :=
  hasRank_of_basis (Module.finBasis k _)

lemma hasRank_H1N (n : ℕ) : HasRank (R := k) (H1N W n) (finrank k (H1N W n)) :=
  hasRank_of_basis (Module.finBasis k _)

/-- Deligne's `det RΓ(𝒪(n·O))` on the cohomology model. -/
abbrev lamD (n : ℕ) : Type _ :=
  detCx (R := k) (H0N W n) (H1N W n) (finrank k (H0N W n)) (finrank k (H1N W n))

/-- **The old `λ(𝒪(n·O))` is Deligne's.** -/
def lamEquiv (n : ℕ) : lam W n ≃ₗ[k] lamD W n :=
  detLineEquiv (B := k) (H1N W n) (H0N W n) _ _

/-- **Any perfect model** of the Čech complex of `𝒪(n·O)` has determinant `λ(𝒪(n·O))`,
canonically (D1c's `modelIso`). -/
def lamModelIso (n : ℕ) {P0 P1 : Type*} [AddCommGroup P0] [Module k P0] [AddCommGroup P1]
    [Module k P1] [Module.Finite k P0] [Module.Projective k P0] [Module.Finite k P1]
    [Module.Projective k P1] {d : P0 →ₗ[k] P1} {u0 : P0 →ₗ[k] Mtw W n × ZRing W}
    {u1 : P1 →ₗ[k] OvRing W} (hu : IsQIso d (cechN W n) u0 u1) {p0 p1 : ℕ}
    (hP0 : HasRank (R := k) P0 p0) (hP1 : HasRank (R := k) P1 p1) :
    detCx (R := k) P0 P1 p0 p1 ≃ₗ[k] lam W n :=
  (modelIso hu (modelN_isQIso W n) hP0 hP1 (hasRank_H0N W n) (hasRank_H1N W n)).trans
    (lamEquiv W n).symm

/-! ### `n = 0`: the line of `weierstrassData` -/

lemma cechN_yEquiv {K : Type} [CommRing K] [Nontrivial K] (W : WeierstrassCurve K) :
    (LinearEquiv.refl K (OvRing W)).toLinearMap ∘ₗ cech2 (resY W).toLinearMap (resZ W).toLinearMap =
      cechN W 0 ∘ₗ ((yEquivMtw W).prodCongr (LinearEquiv.refl K (ZRing W))).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨g, f⟩ := x
  simp [cech2]

/-- **`λ(𝒪)`: the old line is the line of `weierstrassData`** (D4b-2b), on which
`SerreData.det` acts. -/
def lam0EquivDeligne {K : Type} [CommRing K] [Nontrivial K] (W : WeierstrassCurve K) :
    lam W 0 ≃ₗ[K] detCx (R := K) (H0 W) (H1 W) 1 1 :=
  (lamModelIso W 0 ((w_model_isQIso W).comp (isQIso_of_iso _ _ (cechN_yEquiv W)))
    (weierstrass_H0_rank W) (weierstrass_H1_rank W)).symm

/-! ### `𝒪(−m·O)`, `m ≥ 1` -/

/-- The Čech complex of `𝒪(−m·O)` in two-chart form. -/
abbrev cechNeg (m : ℕ) : Fil W (-(m : ℤ)) × ZRing W →ₗ[k] OvRing W :=
  cech2 (Fil W (-(m : ℤ))).subtype (resZ W).toLinearMap

lemma cechNeg_prodComm (m : ℕ) :
    (LinearEquiv.refl k (OvRing W)).toLinearMap ∘ₗ dNeg W m =
      cechNeg W m ∘ₗ (LinearEquiv.prodComm k (ZRing W) (Fil W (-(m : ℤ)))).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨f, h⟩ := x
  simp [cech2]

variable {m : ℕ} (hm : 1 ≤ m)

include hm in
lemma projective_H1Neg : Module.Projective k (H1Neg W m) :=
  haveI := Module.Free.of_basis (h1NegBasis W hm); inferInstance

/-- **The cohomology model of `𝒪(−m·O)`** in two-chart form. -/
theorem modelNeg_isQIso :
    haveI := projective_H1Neg W hm
    IsQIso (0 : H0Neg W m →ₗ[k] H1Neg W m) (cechNeg W m)
      ((LinearEquiv.prodComm k (ZRing W) (Fil W (-(m : ℤ)))).toLinearMap ∘ₗ (H0Neg W m).subtype)
      ((LinearEquiv.refl k (OvRing W)).toLinearMap ∘ₗ cohSec (dNeg W m)) :=
  haveI := projective_H1Neg W hm
  (cohModel_isQIso (dNeg W m) _ (cohSec_spec _)).comp
    (isQIso_of_iso _ _ (cechNeg_prodComm W m))

/-- Deligne's `det RΓ(𝒪(−m·O))` on the cohomology model. -/
abbrev lamNegD (m : ℕ) : Type _ :=
  detCx (R := k) (H0Neg W m) (H1Neg W m) (finrank k (H0Neg W m)) (finrank k (H1Neg W m))

/-- **The old `λ(𝒪(−m·O))` is Deligne's.** -/
def lamNegEquiv : lamNeg W m ≃ₗ[k] lamNegD W m :=
  haveI := Module.Free.of_basis (h1NegBasis W hm)
  haveI := Module.Finite.of_basis (h1NegBasis W hm)
  haveI := Module.Free.of_basis (h0NegBasis W hm)
  haveI := Module.Finite.of_basis (h0NegBasis W hm)
  detLineEquiv (B := k) (H1Neg W m) (H0Neg W m) _ _

/-- **Any perfect model** of the Čech complex of `𝒪(−m·O)` has determinant `λ(𝒪(−m·O))`. -/
def lamNegModelIso {P0 P1 : Type*} [AddCommGroup P0] [Module k P0] [AddCommGroup P1]
    [Module k P1] [Module.Finite k P0] [Module.Projective k P0] [Module.Finite k P1]
    [Module.Projective k P1] {d : P0 →ₗ[k] P1} {u0 : P0 →ₗ[k] Fil W (-(m : ℤ)) × ZRing W}
    {u1 : P1 →ₗ[k] OvRing W} (hu : IsQIso d (cechNeg W m) u0 u1) {p0 p1 : ℕ}
    (hP0 : HasRank (R := k) P0 p0) (hP1 : HasRank (R := k) P1 p1) :
    detCx (R := k) P0 P1 p0 p1 ≃ₗ[k] lamNeg W m :=
  haveI := Module.Free.of_basis (h1NegBasis W hm)
  haveI := Module.Finite.of_basis (h1NegBasis W hm)
  haveI := Module.Free.of_basis (h0NegBasis W hm)
  haveI := Module.Finite.of_basis (h0NegBasis W hm)
  (modelIso hu (modelNeg_isQIso W hm) hP0 hP1 (hasRank_of_basis (h0NegBasis W hm))
    (hasRank_of_basis (h1NegBasis W hm))).trans (lamNegEquiv W hm).symm

end ArithCoh.UniversalWeierstrass
