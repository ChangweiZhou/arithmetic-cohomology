import RequestProject.Deligne.ChartPhi

/-!
# A06 M10g: the fundamental local isomorphism for a chart ring (handoff item 3)

`k` algebraically closed of characteristic 0, `A` finite free over `k[X]` with `Ω_{A/k}` locally
cyclic (`LocCyc`, from `hSmooth` on `X_σ`):
* `isLocalizedModule_kaehler`, `gD`: `Ω_{A/k}` and `Hom_{k[X]}(A, k[X])` localize to the model at `P`;
* `map_Phi_eq`: the localization of `Phi` at `P` is `PsiP` (M10e);
* **`Phi_bijective`** (`bijective_of_isLocalized_maximal`), **`chartKaehlerDual`**:
  `Ω_{A/k} ≃ₗ[k] Hom_{k[X]}(A, k[X])`, `ω ↦ (c ↦ Tr_{L/k(X)}(c · ω/dx))` (`chartKaehlerDual_apply`);
* `exists_chartKaehlerDual`: the same including `A = 0`.
-/

noncomputable section
open Polynomial
universe u

/-- Localization at the image submonoid `S·A` of an `A`-linear map is localization at `S` over `R`. -/
lemma IsLocalizedModule.restrictScalars_of_algebraMapSubmonoid {R : Type*} [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] (S : Submonoid R) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module A M] [IsScalarTower R A M] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : M →ₗ[A] N) [hf : IsLocalizedModule (Algebra.algebraMapSubmonoid A S) f] :
    IsLocalizedModule S (f.restrictScalars R) where
  map_units s := by
    have h := hf.map_units ⟨algebraMap R A s, s, s.2, rfl⟩
    rw [Module.End.isUnit_iff] at h ⊢
    convert h using 1
    funext n; simp [algebraMap_smul]
  surj y := by
    obtain ⟨⟨m, ⟨_, s, hs, rfl⟩⟩, e⟩ := hf.surj y
    exact ⟨⟨m, ⟨s, hs⟩⟩, by simpa [Submonoid.smul_def, algebraMap_smul] using e⟩
  exists_of_eq {x₁ x₂} e := by
    obtain ⟨⟨_, s, hs, rfl⟩, hc⟩ := hf.exists_of_eq e
    exact ⟨⟨s, hs⟩, by simpa [Submonoid.smul_def, algebraMap_smul] using hc⟩

namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (hA : LocCyc k A)

local notation "K" => FractionRing k[X]

section loc
variable (P : Ideal k[X]) [P.IsMaximal]
local notation "TP" => Localization.AtPrime P
local notation "MP" => AdjoinRoot (fP P hA)

instance isLocalizedModule_kaehler :
    IsLocalizedModule P.primeCompl ((KaehlerDifferential.map k k A MP).restrictScalars k[X]) :=
  IsLocalizedModule.restrictScalars_of_algebraMapSubmonoid P.primeCompl _

/-- `A → A_P` as a `k[X]`-linear map. -/
abbrev fA : A →ₗ[k[X]] MP := (IsScalarTower.toAlgHom k[X] A MP).toLinearMap

instance : IsLocalizedModule P.primeCompl (fA hA P) :=
  isLocalizedModule_iff_isLocalization.mpr inferInstance

instance : IsLocalizedModule P.primeCompl (Algebra.linearMap k[X] TP) :=
  (isLocalizedModule_iff_isLocalization' _ _).mpr inferInstance

/-- Localization of `Hom_{k[X]}(A, k[X])` at `P`. -/
abbrev gD : Module.Dual k[X] A →ₗ[k[X]] Module.Dual TP MP :=
  IsLocalizedModule.mapExtendScalars P.primeCompl (fA hA P) (Algebra.linearMap k[X] TP) TP

instance : IsLocalizedModule P.primeCompl (gD hA P) :=
  haveI := Module.finitePresentation_of_projective k[X] A
  Module.FinitePresentation.isLocalizedModule_mapExtendScalars _ _ _ _

omit [CharZero k] in
/-- `k[X]_P`-linear functionals on `A_P` are determined on `A`. -/
lemma dual_ext {φ ψ : Module.Dual TP MP} (h : ∀ a : A, φ (algebraMap A MP a) = ψ (algebraMap A MP a)) :
    φ = ψ := by
  ext m
  obtain ⟨⟨a, ⟨_, p, hp, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid A P.primeCompl) m
  have hm : algebraMap A MP a = (algebraMap k[X] TP p) • IsLocalization.mk' MP a
      (⟨algebraMap k[X] A p, p, hp, rfl⟩ : Algebra.algebraMapSubmonoid A P.primeCompl) := by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k[X] A MP]
    exact (IsLocalization.mk'_spec' MP a _).symm
  have h' := h a
  rw [hm, LinearMap.map_smul, LinearMap.map_smul, smul_eq_mul, smul_eq_mul] at h'
  exact (IsLocalization.map_units TP ⟨p, hp⟩).mul_left_cancel h'

variable [Nontrivial A]

theorem map_Phi_eq :
    IsLocalizedModule.map P.primeCompl ((KaehlerDifferential.map k k A MP).restrictScalars k[X]) (gD hA P)
      (Phi hA) = (PsiP P hA).toLinearMap.restrictScalars k[X] := by
  refine IsLocalizedModule.ext P.primeCompl ((KaehlerDifferential.map k k A MP).restrictScalars k[X])
    (IsLocalizedModule.map_units (gD hA P)) (LinearMap.ext fun ω => ?_)
  rw [LinearMap.comp_apply, IsLocalizedModule.map_apply]
  refine dual_ext hA P fun a => ?_
  letI : Algebra TP K := algTK P
  apply IsFractionRing.injective TP K
  have e1 : (gD hA P (Phi hA ω)) (algebraMap A MP a) = algebraMap k[X] TP (Phi hA ω a) :=
    IsLocalizedModule.map_apply P.primeCompl (fA hA P) (Algebra.linearMap k[X] TP) (Phi hA ω) a
  have e2 : algebraMap TP K (algebraMap k[X] TP (Phi hA ω a)) = algebraMap k[X] K (Phi hA ω a) :=
    (IsScalarTower.algebraMap_apply k[X] TP K _).symm
  exact (congrArg (algebraMap TP K) e1).trans
    (e2.trans ((algebraMap_Phi hA ω a).trans (algebraMap_PsiP hA P ω a).symm))

end loc

variable [Nontrivial A]

/-- **Bijectivity of the trace duality map** (local-global over the maximal ideals of `k[X]`). -/
theorem Phi_bijective : Function.Bijective (Phi hA) :=
  bijective_of_isLocalized_maximal (fun P _ => Ω[AdjoinRoot (fP P hA)⁄k])
    (fun P _ => (KaehlerDifferential.map k k A (AdjoinRoot (fP P hA))).restrictScalars k[X])
    (fun P _ => Module.Dual (Localization.AtPrime P) (AdjoinRoot (fP P hA))) (fun P _ => gD hA P) (Phi hA)
    fun P _ => by rw [map_Phi_eq]; exact (PsiP P hA).bijective

/-- **The fundamental local isomorphism for a chart ring** (handoff item 3):
`Ω_{A/k} ≅ Hom_{k[X]}(A, k[X])`, `ω ↦ (c ↦ Tr_{L/k(X)}(c · ω/dx))`. -/
def chartKaehlerDual : Ω[A⁄k] ≃ₗ[k] Module.Dual k[X] A :=
  (LinearEquiv.ofBijective (Phi hA) (Phi_bijective hA)).restrictScalars k

theorem chartKaehlerDual_apply (ω : Ω[A⁄k]) (c : A) :
    algebraMap k[X] K (chartKaehlerDual hA ω c) =
      Algebra.trace K (Lf k A) (algebraMap A (Lf k A) c * nu hA ω) :=
  algebraMap_Phi hA ω c

omit [Nontrivial A] in
/-- `chartKaehlerDual` including the degenerate chart `A = 0`. -/
theorem exists_chartKaehlerDual : ∃ e : Ω[A⁄k] ≃ₗ[k] Module.Dual k[X] A, ∀ ω c,
    algebraMap k[X] K (e ω c) = Algebra.trace K (Lf k A) (algebraMap A (Lf k A) c * nu hA ω) := by
  rcases subsingleton_or_nontrivial A with hs | hn
  · haveI : Subsingleton Ω[A⁄k] := Module.subsingleton A _
    haveI : Subsingleton (Module.Dual k[X] A) :=
      ⟨fun φ ψ => LinearMap.ext fun a => by rw [Subsingleton.elim a 0, map_zero, map_zero]⟩
    refine ⟨LinearEquiv.ofBijective (0 : Ω[A⁄k] →ₗ[k] Module.Dual k[X] A)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩, fun ω c => ?_⟩
    rw [Subsingleton.elim c 0, map_zero, map_zero, map_zero, zero_mul, map_zero]
  · exact ⟨chartKaehlerDual hA, chartKaehlerDual_apply hA⟩

end ArithCoh.Deligne.A06.LC
