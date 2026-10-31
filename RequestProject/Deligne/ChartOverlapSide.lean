import RequestProject.Deligne.ChartKaehlerDual

/-!
# A06 M11b: `ω/dx` on the localization `A[1/x]` of a chart ring

* **`nu_unique`**: `nu hA` is the unique `A`-linear `Ω_{A/k} → L` with `dx ↦ 1` (M10's `fP'_mul_eq`
  and `isUnit_fP'`);
* `tauL : A[1/x] → L`;
* **`nu01`**: the extension of `nu hA` to `Ω_{A[1/x]/k} → L` (`nu01_map`, `nu01_smul`).
-/

noncomputable section
set_option linter.unusedSectionVars false
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (hA : LocCyc k A)

local notation "dX" => KaehlerDifferential.D k A (algebraMap k[X] A X)

/-- **Uniqueness of `ω/dx`**: an `A`-linear `ν : Ω_{A/k} → L` with `ν(dx) = 1` is `nu hA`. -/
theorem nu_unique (ν : Ω[A⁄k] →ₗ[A] Lf k A) (hν : ν dX = 1) : ν = nu hA := by
  refine LinearMap.ext fun ω => ?_
  have h1 := fP'_mul_eq (P0 k) hA ν hν ω
  have h2 := fP'_mul_eq (P0 k) hA (nu hA) (nu_dx hA) ω
  exact (isUnit_fP' (P0 k) hA).mul_left_cancel (h1.trans h2.symm)

variable (A) (A01 : Type u) [CommRing A01] [Algebra k A01] [Algebra A A01] [IsScalarTower k A A01]
  [IsLocalization.Away (algebraMap k[X] A X) A01]

lemma isUnit_xL : IsUnit (algebraMap A (Lf k A) (algebraMap k[X] A X)) := by
  rw [← IsScalarTower.algebraMap_apply]; exact isUnit_algebraMap_kX X_ne_zero

/-- `A[1/x] → L`. -/
def tauL : A01 →+* Lf k A :=
  IsLocalization.Away.lift (algebraMap k[X] A X) (isUnit_xL (k := k) A)

lemma tauL_algebraMap (a : A) : tauL A A01 (algebraMap A A01 a) = algebraMap A (Lf k A) a :=
  IsLocalization.Away.lift_eq _ _ a

/-- `A[1/x] → L` as an algebra (used locally). -/
abbrev algAL : Algebra A01 (Lf k A) := (tauL A A01).toAlgebra
attribute [local instance] algAL

instance isST_AAL : IsScalarTower A A01 (Lf k A) :=
  IsScalarTower.of_algebraMap_eq fun a => (tauL_algebraMap A A01 a).symm

variable {A}

lemma isUnit_end_xL (s : Submonoid.powers (algebraMap k[X] A X)) :
    IsUnit (algebraMap A (Module.End A (Lf k A)) s) := by
  have : algebraMap A (Module.End A (Lf k A)) s = Algebra.lsmul A A (Lf k A) (algebraMap A (Lf k A) s) := by
    ext l; simp [Algebra.smul_def]
  rw [this]
  obtain ⟨_, n, rfl⟩ := s
  rw [map_pow]
  exact ((isUnit_xL (k := k) A).pow n).map (Algebra.lsmul A A (Lf k A))

/-- **`ω/dx` on the overlap**: the `A[1/x]`-linear extension `Ω_{A[1/x]/k} → L` of `nu hA`. -/
def nu01L : Ω[A01⁄k] →ₗ[A01] Lf k A :=
  (IsLocalizedModule.lift (Submonoid.powers (algebraMap k[X] A X)) (KaehlerDifferential.map k k A A01)
    (nu hA) isUnit_end_xL).extendScalarsOfIsLocalization (Submonoid.powers (algebraMap k[X] A X)) A01

/-- `nu01` as an additive map. -/
def nu01 : Ω[A01⁄k] →+ Lf k A := (nu01L hA A01).toAddMonoidHom

theorem nu01_map (ω : Ω[A⁄k]) : nu01 hA A01 (KaehlerDifferential.map k k A A01 ω) = nu hA ω :=
  IsLocalizedModule.lift_apply _ _ _ isUnit_end_xL ω

theorem nu01_smul (z : A01) (ω : Ω[A01⁄k]) : nu01 hA A01 (z • ω) = tauL A A01 z * nu01 hA A01 ω :=
  (nu01L hA A01).map_smul z ω

end ArithCoh.Deligne.A06.LC
