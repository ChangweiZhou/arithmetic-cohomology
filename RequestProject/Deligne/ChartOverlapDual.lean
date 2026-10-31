import RequestProject.Deligne.ChartOverlapCross
import RequestProject.Deligne.ChartDualTrD
import RequestProject.Deligne.SchemeP1Chart
import RequestProject.Deligne.TraceDualHom
/-!
# A06 M11e: the Kähler trace duals `b0` and `b01` of a `SchemeP1Chart` (handoff item 4 (i), (ii))

For a `SchemeP1Chart` over `k` (algebraically closed, characteristic 0) with finite torsion-free
chart rings and `LocCyc k A₀`:
* `b0 : Ω_{A₀/k} ≃ trD x₀` (M10's `chartKaehlerDual`, via `dualTrD`);
* `Psi01`, **`b01 : Ω_{A₀₁/k} ≃ hom01`**: the localization of `b0` at `x`
  (`IsLocalizedModule.linearEquiv`; `Ω_{A₀₁} = Ω_{A₀}[1/x]`, `k[x^±]^d = k[x]^d[1/x]`);
* **`b01_h0`**: `h0` of `KaehlerTraceChart`, by construction;
* **`lmap_b01`**: `b01(ω)(z) = Tr_{L₀/k(X)}(z · ω/dx)` for all `ω ∈ Ω_{A₀₁/k}`, `z ∈ A₀₁`.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial AlgebraicGeometry
universe u
namespace ArithCoh.Deligne.A06.KTC
open ArithCoh.Deligne.A06.LC ArithCoh.Deligne.A06.TDH ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

section general
variable {R : Type u} [CommRing R] (C : P1Cover R)

lemma ev01_symm_apply (v : Lam R C.d) (z : C.A01) : ((ev01 C).symm v).1 z = ∑ j, C.e01 z j * v j := by
  simp [ev01]

lemma hom01_pow {Θ : C.A01 →ₗ[R] R[T;T⁻¹]} (hΘ : Θ ∈ hom01 C) (n : ℕ) (z : C.A01) :
    Θ (C.ρ0 C.x0 ^ n * z) = T n * Θ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, hΘ, ih, ← mul_assoc, ← T_add]; norm_cast; rw [add_comm]

lemma res0_rho0 (η : trD (R := R) C.x0) (c : C.A0) : (res0 C η).1 (C.ρ0 c) = toLaurent (η.1 c) := by
  rw [res0_eq η ⟨loc0 C η.1, loc0_T C η.1⟩ (loc0_rho0 η.2)]
  exact loc0_rho0 η.2 c

end general

variable {Y : Scheme.{u}} {k : Type u} [Field k] {φ : k →+* Γ(Y, ⊤)} (Ch : SchemeP1Chart φ)

/-- `A₀ → A₀₁` and `A₁ → A₀₁` as algebras (used locally). -/
abbrev alg0 : Algebra Ch.A0 Ch.A01 := Ch.ρ0.toRingHom.toAlgebra
abbrev alg1 : Algebra Ch.A1 Ch.A01 := Ch.ρ1.toRingHom.toAlgebra
attribute [local instance] alg0 alg1
/-- `k[X] → A₀ → A₀₁` (used locally). -/
abbrev algX01 : Algebra k[X] Ch.A01 := ((algebraMap Ch.A0 Ch.A01).comp (algebraMap k[X] Ch.A0)).toAlgebra
attribute [local instance] algX01

lemma st0 : IsScalarTower k Ch.A0 Ch.A01 := IsScalarTower.of_algebraMap_eq fun r => (Ch.ρ0.commutes r).symm
lemma st1 : IsScalarTower k Ch.A1 Ch.A01 := IsScalarTower.of_algebraMap_eq fun r => (Ch.ρ1.commutes r).symm
lemma stX : IsScalarTower k[X] Ch.A0 Ch.A01 := IsScalarTower.of_algebraMap_eq fun _ => rfl
lemma stkX : IsScalarTower k k[X] Ch.A01 := IsScalarTower.of_algebraMap_eq fun r => by
  change algebraMap k Ch.A01 r = Ch.ρ0 (algebraMap k[X] Ch.A0 (algebraMap k k[X] r))
  rw [← IsScalarTower.algebraMap_apply]; exact (Ch.ρ0.commutes r).symm
attribute [local instance] st0 st1 stX stkX

lemma away0 : IsLocalization.Away (algebraMap k[X] Ch.A0 Polynomial.X) Ch.A01 := by
  have h := Ch.loc0; rw [← Ch.algebraMap_X0] at h; exact h
lemma away1 : IsLocalization.Away (algebraMap k[X] Ch.A1 Polynomial.X) Ch.A01 := by
  have h := Ch.loc1; rw [← Ch.algebraMap_X1] at h; exact h
attribute [local instance] away0 away1

variable [IsAlgClosed k] [CharZero k]
  [Module.Finite k[X] Ch.A0] [Module.IsTorsionFree k[X] Ch.A0]
  [Module.Finite k[X] Ch.A1] [Module.IsTorsionFree k[X] Ch.A1]
  (hA0 : LocCyc k Ch.A0) (hA1 : LocCyc k Ch.A1)

/-- **`b0`**: `Ω_{A₀/k} ≃ trD x₀`, `ω ↦ (c ↦ Tr(c · ω/dx))`. -/
def b0 : Ω[Ch.A0⁄k] ≃ₗ[k] trD (R := k) Ch.cover.x0 := ((kdualX hA0).restrictScalars k).trans dualTrD

lemma b0_apply (ω : Ω[Ch.A0⁄k]) (c : Ch.A0) : (b0 Ch hA0 ω).1 c = kdualX hA0 ω c := rfl

/-- The coordinates `ω ↦ (b0 ω (bⱼ))ⱼ`, `k[X]`-linearly. -/
def G0 : Ω[Ch.A0⁄k] ≃ₗ[k[X]] (Fin Ch.cover.d → k[X]) :=
  { (b0 Ch hA0).trans (trDEv Ch.cover.he0) with
    map_smul' := fun p ω => funext fun j => by
      change kdualX hA0 (p • ω) (fr Ch.cover.e0 j) = p * kdualX hA0 ω (fr Ch.cover.e0 j)
      rw [LinearEquiv.map_smul, LinearMap.smul_apply, smul_eq_mul] }

lemma G0_apply (ω : Ω[Ch.A0⁄k]) : G0 Ch hA0 ω = trDEv Ch.cover.he0 (b0 Ch hA0 ω) := rfl

/-- `Ω_{A₀/k} → Ω_{A₀₁/k}`, `k[X]`-linearly. -/
abbrev f0X : Ω[Ch.A0⁄k] →ₗ[k[X]] Ω[Ch.A01⁄k] := (KaehlerDifferential.map k k Ch.A0 Ch.A01).restrictScalars k[X]

instance : IsLocalizedModule (Submonoid.powers (X : k[X])) (f0X Ch) := by
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Ch.A0 (Submonoid.powers (X : k[X]))) Ch.A01 := by
    change IsLocalization ((Submonoid.powers (X : k[X])).map (algebraMap k[X] Ch.A0)) Ch.A01
    rw [Submonoid.map_powers]; exact away0 Ch
  exact IsLocalizedModule.restrictScalars_of_algebraMapSubmonoid _ _

/-- `k[X]^d → k[x^±]^d`. -/
abbrev iAX (d : ℕ) : (Fin d → k[X]) →ₗ[k[X]] Lam k d :=
  LinearMap.pi fun i => Algebra.linearMap k[X] k[T;T⁻¹] ∘ₗ LinearMap.proj i

instance : IsLocalizedModule (Submonoid.powers (X : k[X])) (Algebra.linearMap k[X] k[T;T⁻¹]) :=
  (isLocalizedModule_iff_isLocalization' _ _).mpr inferInstance

/-- **`Ω_{A₀₁/k} ≃ k[x^±]^d`**: the localization at `x` of `G0`. -/
def Psi01 : Ω[Ch.A01⁄k] ≃ₗ[k[X]] Lam k Ch.cover.d :=
  IsLocalizedModule.linearEquiv (Submonoid.powers (X : k[X])) (f0X Ch) (iAX Ch.cover.d ∘ₗ (G0 Ch hA0).toLinearMap)

/-- **`b01`**: `Ω_{A₀₁/k} ≃ Hom_{k[x^±]}(A₀₁, k[x^±])`, the localization of `b0`. -/
def b01 : Ω[Ch.A01⁄k] ≃ₗ[k] hom01 Ch.cover := ((Psi01 Ch hA0).restrictScalars k).trans (ev01 Ch.cover).symm

theorem b01_map (ω : Ω[Ch.A0⁄k]) :
    b01 Ch hA0 (KaehlerDifferential.map k k Ch.A0 Ch.A01 ω) = res0 Ch.cover (b0 Ch hA0 ω) := by
  change (ev01 Ch.cover).symm (Psi01 Ch hA0 (f0X Ch ω)) = _
  rw [Psi01, IsLocalizedModule.linearEquiv_apply]
  rfl

/-- **`h0` by construction.** -/
theorem b01_h0 (b a c : Ch.A0) :
    (b01 Ch hA0 (Ch.ρ0 b • KaehlerDifferential.D k Ch.A01 (Ch.ρ0 a))).1 (Ch.cover.ρ0 c) =
      toLaurent ((b0 Ch hA0 (b • KaehlerDifferential.D k Ch.A0 a)).1 c) := by
  have : Ch.ρ0 b • KaehlerDifferential.D k Ch.A01 (Ch.ρ0 a) =
      KaehlerDifferential.map k k Ch.A0 Ch.A01 (b • KaehlerDifferential.D k Ch.A0 a) := by
    rw [LinearMap.map_smul, KaehlerDifferential.map_D]; rfl
  rw [this, b01_map]
  exact res0_rho0 Ch.cover _ c

theorem b01_smul (p : k[X]) (ω : Ω[Ch.A01⁄k]) (z : Ch.A01) :
    (b01 Ch hA0 (p • ω)).1 z = toLaurent p * (b01 Ch hA0 ω).1 z := by
  change ((ev01 Ch.cover).symm (Psi01 Ch hA0 (p • ω))).1 z = _
  rw [LinearEquiv.map_smul]
  change _ = toLaurent p * ((ev01 Ch.cover).symm (Psi01 Ch hA0 ω)).1 z
  rw [ev01_symm_apply, ev01_symm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, Algebra.smul_def, algebraMap_eq_toLaurent]; ring

local notation "K" => FractionRing k[X]

/-- **`b01` is the trace pairing on the overlap**:
`b01(ω)(z) = Tr_{L₀/k(X)}(z · ω/dx)` in `k(X)` (`x`-power clearing to `b01_h0`). -/
theorem lmap_b01 (ω : Ω[Ch.A01⁄k]) (z : Ch.A01) :
    lmap k ((b01 Ch hA0 ω).1 z) =
      Algebra.trace K (Lf k Ch.A0) (tauL (k := k) Ch.A0 Ch.A01 z * nu01 hA0 Ch.A01 ω) := by
  obtain ⟨⟨ω0, ⟨_, N, rfl⟩⟩, hN⟩ := IsLocalizedModule.surj (Submonoid.powers (X : k[X])) (f0X Ch) ω
  rw [Submonoid.smul_def] at hN
  change (X : k[X]) ^ N • ω = KaehlerDifferential.map k k Ch.A0 Ch.A01 ω0 at hN
  obtain ⟨M, c, hM⟩ := Ch.hloc0 z
  set xL := algebraMap Ch.A0 (Lf k Ch.A0) (algebraMap k[X] Ch.A0 X)
  have hxL : xL = algebraMap K (Lf k Ch.A0) (XK k) := algebraMap_xL Ch.A0
  have e1 : (b01 Ch hA0 ((X : k[X]) ^ N • ω)).1 (Ch.ρ0 (algebraMap k[X] Ch.A0 X) ^ M * z) =
      T N * (T M * (b01 Ch hA0 ω).1 z) :=
    (hom01_pow Ch.cover (b01 Ch hA0 _).2 M z).trans (by rw [b01_smul, toLaurent_X_pow, mul_left_comm])
  rw [hN, hM, b01_map] at e1
  rw [show (res0 Ch.cover (b0 Ch hA0 ω0)).1 (Ch.ρ0 c) = _ from res0_rho0 Ch.cover _ c] at e1
  have e2 := congrArg (lmap k) e1
  rw [lmap_toLaurent, b0_apply, kdualX_apply, (lmap k).map_mul, (lmap k).map_mul, lmap_T, lmap_T] at e2
  have e3 : algebraMap Ch.A0 (Lf k Ch.A0) c = xL ^ M * tauL (k := k) Ch.A0 Ch.A01 z := by
    rw [← tauL_algebraMap Ch.A0 Ch.A01 c]
    change tauL (k := k) Ch.A0 Ch.A01 (Ch.ρ0 c) = _
    rw [← hM, map_mul, map_pow]
    congr 2
    exact tauL_algebraMap Ch.A0 Ch.A01 _
  have e4 : nu hA0 ω0 = xL ^ N * nu01 hA0 Ch.A01 ω := by
    rw [← nu01_map hA0 Ch.A01 ω0, ← hN, ← algebraMap_smul Ch.A01 ((X : k[X]) ^ N) ω, nu01_smul, map_pow, map_pow]
    congr 2
    exact tauL_algebraMap Ch.A0 Ch.A01 _
  rw [e3, e4, hxL, show (algebraMap K (Lf k Ch.A0)) (XK k) ^ M * tauL (k := k) Ch.A0 Ch.A01 z *
      ((algebraMap K (Lf k Ch.A0)) (XK k) ^ N * nu01 hA0 Ch.A01 ω) = algebraMap K (Lf k Ch.A0) (XK k ^ M * XK k ^ N) *
      (tauL (k := k) Ch.A0 Ch.A01 z * nu01 hA0 Ch.A01 ω) by rw [map_mul, map_pow, map_pow]; ring,
    trace_algebraMap_mul] at e2
  have h0 : XK k ^ M * XK k ^ N ≠ 0 := mul_ne_zero (pow_ne_zero _ (XK_ne_zero k)) (pow_ne_zero _ (XK_ne_zero k))
  apply mul_left_cancel₀ h0
  simp only [zpow_natCast] at e2
  rw [e2]; ring

end ArithCoh.Deligne.A06.KTC
