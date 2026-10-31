import RequestProject.Deligne.ChartTraceCompare
import Mathlib.RingTheory.Spectrum.Maximal.Localization
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.Algebra.Module.FinitePresentation

/-!
# A06 M10f: the trace duality map has polynomial values

* **`Phi0_mem`**: `Tr_{L/k(X)}(c · ω/dx) ∈ k[X]` (it lies in every `k[X]_P`, by `algebraMap_PsiP`, and
  `MaximalSpectrum.iInf_localization_eq_bot`);
* **`Phi`**: `Ω_{A/k} →ₗ[k[X]] Hom_{k[X]}(A, k[X])`, `algebraMap_Phi`.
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

omit [IsAlgClosed k] [CharZero k] in
lemma mem_ofField {P : Ideal k[X]} [P.IsPrime] {x : K} {a s : k[X]} (hs : s ∈ P.primeCompl)
    (h : x * algebraMap k[X] K s = algebraMap k[X] K a) :
    x ∈ Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors := by
  have hs0 : algebraMap k[X] K s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (P.primeCompl_le_nonZeroDivisors hs)
  exact ⟨a, s, hs, by rw [← h, mul_inv_cancel_right₀ hs0]⟩

lemma Phi0_smul (ω : Ω[A⁄k]) (p : k[X]) (c : A) :
    Phi0 hA ω (p • c) = algebraMap k[X] K p * Phi0 hA ω c := by
  rw [Phi0, Phi0, Algebra.smul_def, (algebraMap A (Lf k A)).map_mul,
    ← IsScalarTower.algebraMap_apply k[X] A (Lf k A), IsScalarTower.algebraMap_apply k[X] K (Lf k A),
    mul_assoc, trace_algebraMap_mul]

lemma Phi0_smul_left (ω : Ω[A⁄k]) (p : k[X]) (c : A) :
    Phi0 hA (p • ω) c = algebraMap k[X] K p * Phi0 hA ω c := by
  rw [Phi0, Phi0, show p • ω = algebraMap k[X] A p • ω from (algebraMap_smul A p ω).symm,
    LinearMap.map_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k[X] A (Lf k A),
    IsScalarTower.algebraMap_apply k[X] K (Lf k A), mul_left_comm, trace_algebraMap_mul]

lemma Phi0_add (ω : Ω[A⁄k]) (c d : A) : Phi0 hA ω (c + d) = Phi0 hA ω c + Phi0 hA ω d := by
  simp only [Phi0, map_add, add_mul]

lemma Phi0_add_left (ω η : Ω[A⁄k]) (c : A) : Phi0 hA (ω + η) c = Phi0 hA ω c + Phi0 hA η c := by
  simp only [Phi0, map_add, mul_add]

/-- **The values of `Tr(c · ω/dx)` are polynomials** (they lie in every `k[X]_P`). -/
theorem Phi0_mem [Nontrivial A] (ω : Ω[A⁄k]) (c : A) : ∃ p : k[X], algebraMap k[X] K p = Phi0 hA ω c := by
  have hmem : Phi0 hA ω c ∈ (⊥ : Subalgebra k[X] K) := by
    rw [← MaximalSpectrum.iInf_localization_eq_bot k[X] K, Algebra.mem_iInf]
    intro v
    haveI := v.isMaximal
    letI : Algebra (Localization.AtPrime v.asIdeal) K := algTK v.asIdeal
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl
      (PsiP v.asIdeal hA (KaehlerDifferential.map k k A _ ω) (algebraMap A _ c))
    refine mem_ofField s.2 (a := a) ?_
    rw [← algebraMap_PsiP hA v.asIdeal, ← hs, IsScalarTower.algebraMap_apply k[X] (Localization.AtPrime v.asIdeal) K,
      IsScalarTower.algebraMap_apply k[X] (Localization.AtPrime v.asIdeal) K a, ← map_mul,
      IsLocalization.mk'_spec]
  obtain ⟨p, hp⟩ := Algebra.mem_bot.mp hmem
  exact ⟨p, hp⟩

variable [Nontrivial A]

/-- **The trace duality map** `Φ(ω)(c) = Tr_{L/k(X)}(c · ω/dx) ∈ k[X]`. -/
def Phi : Ω[A⁄k] →ₗ[k[X]] Module.Dual k[X] A where
  toFun ω :=
    { toFun := fun c => (Phi0_mem hA ω c).choose
      map_add' := fun c d => IsFractionRing.injective k[X] K <| by
        rw [map_add, (Phi0_mem hA ω _).choose_spec, (Phi0_mem hA ω _).choose_spec,
          (Phi0_mem hA ω _).choose_spec, Phi0_add]
      map_smul' := fun p c => IsFractionRing.injective k[X] K <| by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, (Phi0_mem hA ω _).choose_spec,
          (Phi0_mem hA ω _).choose_spec, Phi0_smul] }
  map_add' ω η := LinearMap.ext fun c => IsFractionRing.injective k[X] K <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    rw [(Phi0_mem hA _ _).choose_spec, (Phi0_mem hA _ _).choose_spec,
      (Phi0_mem hA _ _).choose_spec, Phi0_add_left]
  map_smul' p ω := LinearMap.ext fun c => IsFractionRing.injective k[X] K <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
      map_mul]
    rw [(Phi0_mem hA _ _).choose_spec, (Phi0_mem hA _ _).choose_spec, Phi0_smul_left]

theorem algebraMap_Phi (ω : Ω[A⁄k]) (c : A) : algebraMap k[X] K (Phi hA ω c) = Phi0 hA ω c :=
  (Phi0_mem hA ω c).choose_spec

end ArithCoh.Deligne.A06.LC
