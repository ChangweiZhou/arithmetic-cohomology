import RequestProject.Deligne.ChartLocalDual

/-!
# A06 M10d: `ω/dx` with values in `L = A ⊗_{k[X]} k(X)`

* `Lf k A = L`, `algML`: the model at `P` maps to `L`;
* **`isUnit_fP'`**: `f'(θ)` is a unit in `L`;
* `nuP P hA : Ω_{A/k} →ₗ[A] L`, `ω ↦ ψ(ω)/f'(θ)`, with `nuP_dx : nuP (dx) = 1`;
* **`fP'_mul_eq`** (uniqueness of `ω/dx`): every `A`-linear `ν` with `ν(dx) = 1` satisfies
  `f'(θ) ν(ω) = ψ(ω)` on the model at every `P` (extension to `Ω_{A_P/k}` and `psiP_rel`).
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK

/-- `L = A ⊗_{k[X]} k(X)`. -/
abbrev Lf (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k[X] A] : Type u := Localization (Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X]))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (P : Ideal k[X]) [P.IsMaximal] (hA : LocCyc k A)

local notation "TP" => Localization.AtPrime P
local notation "MP" => AdjoinRoot (fP P hA)
local notation "dX" => KaehlerDifferential.D k A (algebraMap k[X] A X)

lemma map_units_ML (y : Algebra.algebraMapSubmonoid A P.primeCompl) : IsUnit (algebraMap A (Lf k A) y) := by
  obtain ⟨_, p, hp, rfl⟩ := y
  exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X])) (Lf k A)
    ⟨algebraMap k[X] A p, p, P.primeCompl_le_nonZeroDivisors hp, rfl⟩

/-- The local model maps to `L`. -/
instance algML : Algebra MP (Lf k A) :=
  (IsLocalization.lift (M := Algebra.algebraMapSubmonoid A P.primeCompl) (map_units_ML P)).toAlgebra

instance : IsScalarTower A MP (Lf k A) :=
  IsScalarTower.of_algebraMap_eq fun a => (IsLocalization.lift_eq (map_units_ML P) a).symm

lemma isUnit_algebraMap_kX {p : k[X]} (hp : p ≠ 0) : IsUnit (algebraMap k[X] (Lf k A) p) := by
  rw [IsScalarTower.algebraMap_apply k[X] A (Lf k A)]
  exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X])) (Lf k A)
    ⟨algebraMap k[X] A p, p, mem_nonZeroDivisors_of_ne_zero hp, rfl⟩

lemma algebraMap_kX_ML (p : k[X]) :
    algebraMap MP (Lf k A) (algebraMap k[X] MP p) = algebraMap k[X] (Lf k A) p := by
  rw [IsScalarTower.algebraMap_apply k[X] A MP, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- **`f'(θ)` is a unit in `L`** (generic étaleness, `sepP`). -/
theorem isUnit_fP' : IsUnit (algebraMap MP (Lf k A) (AdjoinRoot.mk (fP P hA) (derivative (fP P hA)))) := by
  obtain ⟨s, hs, v, hv⟩ := sepP P hA
  obtain ⟨⟨p, q⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl s
  have hp : p ≠ 0 := by
    rintro rfl; simp only [IsLocalization.mk'_zero] at hs; exact zero_notMem_nonZeroDivisors hs
  have h1 : algebraMap MP (Lf k A) (v * AdjoinRoot.mk (fP P hA) (derivative (fP P hA))) *
      algebraMap k[X] (Lf k A) q = algebraMap k[X] (Lf k A) p := by
    rw [hv, ← algebraMap_kX_ML P hA, ← map_mul, IsScalarTower.algebraMap_apply k[X] TP MP q, ← map_mul,
      IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply k[X] TP MP, algebraMap_kX_ML P hA]
  rw [map_mul] at h1
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (h1 ▸ isUnit_algebraMap_kX hp))

/-- `ω ↦ ψ(ω)/f'(θ) = ω/dx ∈ L`, computed on the model at `P`. -/
def nuP : Ω[A⁄k] →ₗ[A] Lf k A :=
  LinearMap.mulLeft A ((isUnit_fP' P hA).unit⁻¹ : (Lf k A)ˣ).1 ∘ₗ
    (IsScalarTower.toAlgHom A MP (Lf k A)).toLinearMap ∘ₗ (psiP P hA).restrictScalars A ∘ₗ
      KaehlerDifferential.map k k A MP

lemma nuP_apply (ω : Ω[A⁄k]) : nuP P hA ω = ((isUnit_fP' P hA).unit⁻¹ : (Lf k A)ˣ).1 *
    algebraMap MP (Lf k A) (psiP P hA (KaehlerDifferential.map k k A MP ω)) := rfl

lemma map_dX : KaehlerDifferential.map k k A MP dX = KaehlerDifferential.D k MP (algebraMap k[X] MP X) := by
  rw [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]

theorem nuP_dx : nuP P hA dX = 1 := by
  rw [nuP_apply, map_dX, psiP_dx]; exact (isUnit_fP' P hA).val_inv_mul

/-- **Uniqueness of `ω/dx`**: any `A`-linear `ν : Ω_{A/k} → L` with `ν(dx) = 1` satisfies
`f'(θ) ν(ω) = ψ(ω)` on the model at every `P`. -/
theorem fP'_mul_eq (ν : Ω[A⁄k] →ₗ[A] Lf k A) (hν : ν dX = 1) (ω : Ω[A⁄k]) :
    algebraMap MP (Lf k A) (AdjoinRoot.mk (fP P hA) (derivative (fP P hA))) * ν ω =
      algebraMap MP (Lf k A) (psiP P hA (KaehlerDifferential.map k k A MP ω)) := by
  set S := Algebra.algebraMapSubmonoid A P.primeCompl
  have hu : ∀ x : S, IsUnit (algebraMap A (Module.End A (Lf k A)) x) := fun x => by
    have : algebraMap A (Module.End A (Lf k A)) x = Algebra.lsmul A A (Lf k A) (algebraMap A (Lf k A) x) := by
      ext l; simp [Algebra.smul_def]
    rw [this]; exact (map_units_ML P x).map _
  let ν' : Ω[MP⁄k] →ₗ[MP] Lf k A :=
    (IsLocalizedModule.lift S (KaehlerDifferential.map k k A MP) ν hu).extendScalarsOfIsLocalization S MP
  have hν' : ∀ η, ν' (KaehlerDifferential.map k k A MP η) = ν η := fun η =>
    IsLocalizedModule.lift_apply S _ ν hu η
  have h := congrArg ν' (psiP_rel P hA (KaehlerDifferential.map k k A MP ω))
  rw [LinearMap.map_smul, LinearMap.map_smul, ← map_dX, hν', hν', hν, Algebra.smul_def,
    Algebra.smul_def, mul_one] at h
  exact h

end ArithCoh.Deligne.A06.LC
