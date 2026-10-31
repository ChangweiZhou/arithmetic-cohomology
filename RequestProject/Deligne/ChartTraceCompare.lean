import RequestProject.Deligne.ChartNu
import Mathlib.RingTheory.Localization.NormTrace

/-!
# A06 M10e: the global trace pairing and its local comparison

* `nu hA = ω/dx` (built at `P₀ = (X)`), `nu_dx`;
* `Phi0 hA ω c = Tr_{L/k(X)}(c · ω/dx)`;
* **`algebraMap_PsiP`**: at every maximal `P`, `PsiP(ω_P)(c) = Phi0 ω c` in `k(X)` (cancel `s = v f'(θ)`,
  `Algebra.trace_localization`, `fP'_mul_eq`).
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (hA : LocCyc k A)

local notation "K" => FractionRing k[X]
local notation "dX" => KaehlerDifferential.D k A (algebraMap k[X] A X)

/-- The base point `(X)` used to construct `ω/dx`. -/
abbrev P0 (k : Type u) [Field k] : Ideal k[X] := Ideal.span {X - C 0}

/-- **`ω ↦ ω/dx ∈ L`**: the `A`-linear map `Ω_{A/k} → L` with `dx ↦ 1`. -/
def nu : Ω[A⁄k] →ₗ[A] Lf k A := nuP (P0 k) hA

theorem nu_dx : nu hA dX = 1 := nuP_dx (P0 k) hA

/-- **The global trace pairing** `Φ₀(ω)(c) = Tr_{L/k(X)}(c · ω/dx)`. -/
def Phi0 (ω : Ω[A⁄k]) (c : A) : K := Algebra.trace K (Lf k A) (algebraMap A (Lf k A) c * nu hA ω)

omit [IsAlgClosed k] [CharZero k] [Algebra k A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] in
lemma trace_algebraMap_mul (a : K) (y : Lf k A) :
    Algebra.trace K (Lf k A) (algebraMap K (Lf k A) a * y) = a * Algebra.trace K (Lf k A) y := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

omit [IsAlgClosed k] [CharZero k] in
lemma cancel_K {a x y : K} (ha : a ≠ 0) (h : a * x = a * y) : x = y := mul_left_cancel₀ ha h

variable (P : Ideal k[X]) [P.IsMaximal]
local notation "TP" => Localization.AtPrime P
local notation "MP" => AdjoinRoot (fP P hA)

/-- `k[X]_P → k(X)` (Mathlib's instance, pinned to avoid a slow search). -/
abbrev algTK : Algebra TP K := IsLocalization.instAlgebraLocalizationAtPrime P
attribute [local instance] algTK

/-- `k[X]_P → k(X) → L`. -/
abbrev algTL : Algebra TP (Lf k A) := ((algebraMap K (Lf k A)).comp (algebraMap TP K)).toAlgebra
attribute [local instance] algTL

instance isST_KL : IsScalarTower k[X] K (Lf k A) := IsScalarTower.of_algebraMap_eq fun x =>
  (IsLocalization.map_eq (T := Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X]))
    (nonZeroDivisors k[X]).le_comap_map x).symm

instance : IsScalarTower TP K (Lf k A) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : IsScalarTower TP MP (Lf k A) := IsScalarTower.of_algebraMap_eq' <|
  IsLocalization.ringHom_ext P.primeCompl <| RingHom.ext fun p => by
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply k[X] TP MP, algebraMap_kX_ML P hA,
      show algebraMap TP (Lf k A) = (algebraMap K (Lf k A)).comp (algebraMap TP K) from rfl,
      RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k[X] TP K,
      ← IsScalarTower.algebraMap_apply k[X] K (Lf k A)]

instance : IsLocalization ((nonZeroDivisors k[X]).map (algebraMap k[X] TP)) K :=
  IsLocalization.isLocalization_of_submonoid_le TP K P.primeCompl _ P.primeCompl_le_nonZeroDivisors

instance : IsLocalization (Algebra.algebraMapSubmonoid MP ((nonZeroDivisors k[X]).map (algebraMap k[X] TP)))
    (Lf k A) := by
  have h := IsLocalization.isLocalization_of_submonoid_le MP (Lf k A)
    (Algebra.algebraMapSubmonoid A P.primeCompl) (Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X]))
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p, P.primeCompl_le_nonZeroDivisors hp, rfl⟩)
  convert h using 1
  ext x
  simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map]
  constructor <;> rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  · exact ⟨_, ⟨p, hp, rfl⟩, by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩
  · exact ⟨_, ⟨p, hp, rfl⟩, by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]⟩

instance : Module.Free TP MP := Module.Free.of_basis (AdjoinRoot.powerBasis' (cp_monic TP (genP P hA))).basis
instance : Module.Finite TP MP := Module.Finite.of_basis (AdjoinRoot.powerBasis' (cp_monic TP (genP P hA))).basis

variable [Nontrivial A]

/-- **Comparison**: on the model at `P`, the local duality `PsiP` is `c ↦ Tr_{L/k(X)}(c · ω/dx)`. -/
theorem algebraMap_PsiP (ω : Ω[A⁄k]) (c : A) :
    algebraMap TP K (PsiP P hA (KaehlerDifferential.map k k A MP ω) (algebraMap A MP c)) = Phi0 hA ω c := by
  obtain ⟨s, hs, v, hv⟩ := sepP P hA
  set ψ := psiP P hA (KaehlerDifferential.map k k A MP ω)
  set c' := algebraMap A MP c
  have h1 : Algebra.trace TP MP (v * c' * ψ) = s * PsiP P hA (KaehlerDifferential.map k k A MP ω) c' := by
    rw [PsiP_trace, show AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) * (v * c') = s • c' by
      rw [Algebra.smul_def, ← hv]; ring, LinearMap.map_smul, smul_eq_mul]
  have h2 : Algebra.trace K (Lf k A) (algebraMap MP (Lf k A) (v * c' * ψ)) =
      algebraMap TP K s * algebraMap TP K (PsiP P hA (KaehlerDifferential.map k k A MP ω) c') := by
    exact (Algebra.trace_localization (Rₘ := K) (Sₘ := Lf k A) TP
      ((nonZeroDivisors k[X]).map (algebraMap k[X] TP)) (v * c' * ψ)).trans (by rw [h1, map_mul])
  have h3 : algebraMap MP (Lf k A) (v * c' * ψ) =
      algebraMap K (Lf k A) (algebraMap TP K s) * (algebraMap A (Lf k A) c * nu hA ω) := by
    rw [← IsScalarTower.algebraMap_apply TP K (Lf k A), IsScalarTower.algebraMap_apply TP MP (Lf k A), ← hv,
      map_mul, map_mul, map_mul, ← fP'_mul_eq P hA (nu hA) (nu_dx hA) ω,
      IsScalarTower.algebraMap_apply A MP (Lf k A) c]
    ring
  have hsK : algebraMap TP K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  have h4 : Algebra.trace K (Lf k A) (algebraMap K (Lf k A) (algebraMap TP K s) *
      (algebraMap A (Lf k A) c * nu hA ω)) = algebraMap TP K s * Phi0 hA ω c := by
    exact trace_algebraMap_mul _ _
  have h5 := h2.symm.trans ((congrArg (Algebra.trace K (Lf k A)) h3).trans h4)
  exact cancel_K hsK h5

end ArithCoh.Deligne.A06.LC
