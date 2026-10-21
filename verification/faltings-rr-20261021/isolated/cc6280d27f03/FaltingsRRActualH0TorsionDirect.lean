import FaltingsOriginalQuotientProjectiveCut
import Lean.Util.CollectAxioms

/-! Source-only RR-local application of the existing flat section-ring,
original local-frame, sheaf uniqueness, and H0 section APIs to C.f itself.
The supported-divisor H0 theorem is not applied to an incompatible carrier.
No new generic flatness theorem or common-model import closure is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
include hL

/-- The actual structural flatness and actual local line frames make H0
of this arithmetic curve torsion-free, with its original base action. -/
theorem originalArithmeticH0_isTorsionFree_direct :
    Module.IsTorsionFree (𝓞 K) (HR (baseHom C.f) L 0) := by
  refine ⟨fun r hr a b hab => ?_⟩
  have hsub : r • (a - b) = 0 := by rw [smul_sub, sub_eq_zero]; exact hab
  rw [← sub_eq_zero]
  apply (H0AddEquiv (modAb L) ⊤).injective
  rw [map_zero]
  let s : Γ(L, ⊤) := H0AddEquiv (modAb L) ⊤ (a - b)
  have hs : baseSec (baseHom C.f) ⊤ r • s = 0 := by
    have h := H0AddEquiv_comp_mk₀ (⊤ : C.X.Opens) (a - b : (modAb L).H' 0 ⊤)
      (baseAct (baseHom C.f) L r)
    rw [baseAct_app] at h
    rw [← h]
    change H0AddEquiv (modAb L) ⊤ (r • (a - b)) = 0
    rw [hsub, map_zero]
  have hframes := ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL
  choose U hxU hU using hframes
  have hbasis : ∀ x : C.X, ∃ V : C.X.Opens, IsAffineOpen V ∧ x ∈ V ∧ V ≤ U x := by
    intro x
    obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp C.X.isBasis_affineOpens) (hxU x)
    exact ⟨V, hV, hxV, hVU⟩
  choose V hVaff hxV hVU using hbasis
  have hcov : (⊤ : C.X.Opens) ≤ ⨆ x, V x := fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩
  change s = 0
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩ V ⊤
    (fun x => homOfLE le_top) hcov s 0 (fun x => ?_)
  let t := (hU x).some
  rw [map_zero]
  apply (t.e (V x) (hVU x)).injective
  rw [map_zero]
  let ψ : 𝓞 K →+* Γ(C.X, V x) :=
    (C.f.appLE ⊤ (V x) le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom
  have hflat : RingHom.Flat (C.f.appLE ⊤ (V x) le_top).hom :=
    HasRingHomProperty.appLE @Flat C.f C.flat
      ⟨⊤, isAffineOpen_top _⟩ ⟨V x, hVaff x⟩ le_top
  have hψflat : ψ.Flat := RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv)) hflat
  letI := ψ.toAlgebra
  letI : Module.Flat (𝓞 K) Γ(C.X, V x) := hψflat
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := Γ(C.X, V x))
    (IsRegular.of_ne_zero hr.ne_zero)
  apply hreg
  change ψ r * _ = ψ r * 0
  have hlocal : L.presheaf.map (homOfLE (le_top : V x ≤ ⊤)).op
      (baseSec (baseHom C.f) ⊤ r • s) = 0 := by rw [hs, map_zero]
  rw [Scheme.Modules.map_smul] at hlocal
  change resO le_top (baseSec (baseHom C.f) ⊤ r) • _ = 0 at hlocal
  rw [resO_baseSec] at hlocal
  change baseSec (baseHom C.f) (V x) r * _ = _
  rw [mul_zero, ← smul_eq_mul, ← LinearEquiv.map_smul, hlocal, map_zero]

theorem originalArithmeticH0_torsion_card_direct :
    Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) = 1 := by
  have h := Submodule.isTorsionFree_iff_torsion_eq_bot.mp
    (originalArithmeticH0_isTorsionFree_direct C L hL)
  rw [h]
  exact Nat.card_unique

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [
      ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticH0_isTorsionFree_direct,
      ``ArithCoh.Faltings.RiemannRochConstruction.originalArithmeticH0_torsion_card_direct] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
