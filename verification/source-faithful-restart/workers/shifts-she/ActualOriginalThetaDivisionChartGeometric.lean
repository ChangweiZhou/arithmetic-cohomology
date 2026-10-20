import ActualOriginalThetaDivisionChartResidue

/-! **Geometric integrality of the actual division normalization, via the marked chart.**

For the ORIGINAL elliptic curve `E/k` (characteristic `0`), `N = effLevel n`, and ANY field
extension `L/k`:

* `L ⊗[k] k[E_aff] ≃+* L[E_aff]` (`tensorCoordEquiv`), hence `L ⊗[k] k[E_aff]` is a domain;
* localizing at `ΨSq_N ≠ 0` keeps it a domain (`isDomain_tensor_away`, a general flat-base-change
  statement over a field);
* through the chart `chartEquiv : k[E_aff][1/ΨSq_N] ≃ₐ[k] normRing E n`, the actual
  normalization `DivRing E n = coordRing k (xG E) (QFieldX E n)` satisfies
  `IsDomain (DivRing E n ⊗[k] L)` (`isDomain_divRing_tensor`).

This is a statement AFTER base change to an arbitrary field `L`, not just a domain property of
`DivRing E n` itself. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartGeometric
open TensorProduct Polynomial WeierstrassCurve
open ActualOriginalThetaDivisionChartIntegral ActualOriginalThetaDivisionChartIso
open ActualOriginalThetaDivisionChartResidue

/-- Base change of the affine coordinate ring of a Weierstrass curve to a field `L`. -/
def tensorCoordEquiv {K : Type*} [Field K] (E : WeierstrassCurve K) (L : Type*) [Field L]
    [Algebra K L] :
    L ⊗[K] E.toAffine.CoordinateRing ≃+* (E.map (algebraMap K L)).toAffine.CoordinateRing := by
  refine (AdjoinRoot.tensorAlgEquiv (R := K) (S := K[X]) (T := L) E.toAffine.polynomial
    _ rfl).toRingEquiv.trans ?_
  refine AdjoinRoot.mapRingEquiv (polyEquivTensor' K L).symm.toRingEquiv _ _ ?_
  rw [Polynomial.map_map]
  refine (Associated.refl _).trans (Associated.of_eq ?_)
  rw [Affine.map_polynomial]
  congr 1
  refine RingHom.ext fun p => ?_
  change (polyEquivTensor K L).symm (1 ⊗ₜ p) = p.map (algebraMap K L)
  rw [polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

/-- The affine coordinate ring of a Weierstrass curve stays a domain after any field extension. -/
theorem isDomain_tensor_coord {K : Type*} [Field K] (E : WeierstrassCurve K) (L : Type*)
    [Field L] [Algebra K L] : IsDomain (L ⊗[K] E.toAffine.CoordinateRing) :=
  (tensorCoordEquiv E L).toMulEquiv.isDomain

/-- Over a field `K`, if `L ⊗[K] A` is a domain then so is `L ⊗[K] A[1/s]` for `s ≠ 0`. -/
theorem isDomain_tensor_away {K A L : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [CommRing L] [Algebra K L] (s : A) (hs : s ≠ 0) [IsDomain (L ⊗[K] A)] :
    IsDomain (L ⊗[K] Localization.Away s) := by
  set ι : L ⊗[K] A →ₐ[K] L ⊗[K] Localization.Away s :=
    Algebra.TensorProduct.map (AlgHom.id K L) (IsScalarTower.toAlgHom K A (Localization.Away s))
  have hinj : Function.Injective ι := by
    have h1 : Function.Injective (IsScalarTower.toAlgHom K A (Localization.Away s)) :=
      IsLocalization.injective (Localization.Away s)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
    exact Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom K A (Localization.Away s)).toLinearMap h1
  set u : L ⊗[K] Localization.Away s := 1 ⊗ₜ algebraMap A _ s
  have hu : IsUnit u := by
    have : IsUnit (algebraMap A (Localization.Away s) s) := IsLocalization.Away.algebraMap_isUnit s
    obtain ⟨v, hv⟩ := this.exists_right_inv
    exact isUnit_iff_exists_inv.mpr ⟨1 ⊗ₜ v, by simp [u, hv, Algebra.TensorProduct.one_def]⟩
  have hι : ∀ m : ℕ, ι (1 ⊗ₜ s ^ m) = u ^ m := fun m => by
    simp [ι, u, Algebra.TensorProduct.tmul_pow]
  have hrep : ∀ y : L ⊗[K] Localization.Away s, ∃ (n : ℕ) (x : L ⊗[K] A), ι x = y * u ^ n := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul l a =>
      obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) a
      refine ⟨n, l ⊗ₜ b, ?_⟩
      simp only [u, ι, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IsScalarTower.coe_toAlgHom', Algebra.TensorProduct.tmul_pow, one_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      congr 1
      rw [← map_pow, IsLocalization.mk'_spec]
    | add y z hy hz =>
      obtain ⟨n, x, hx⟩ := hy
      obtain ⟨m, x', hx'⟩ := hz
      refine ⟨n + m, x * (1 ⊗ₜ s ^ m) + x' * (1 ⊗ₜ s ^ n), ?_⟩
      rw [map_add, map_mul, map_mul, hι, hι, hx, hx']
      ring
  haveI : Nontrivial (L ⊗[K] Localization.Away s) :=
    ⟨⟨0, 1, fun h => zero_ne_one (hinj (by rw [map_zero, map_one, h]))⟩⟩
  haveI : NoZeroDivisors (L ⊗[K] Localization.Away s) := by
    refine ⟨fun {a b} hab => ?_⟩
    obtain ⟨n, x, hx⟩ := hrep a
    obtain ⟨m, x', hx'⟩ := hrep b
    have h0 : ι (x * x') = 0 := by
      rw [map_mul, hx, hx', mul_mul_mul_comm, hab, zero_mul]
    rw [← map_zero ι] at h0
    rcases mul_eq_zero.mp (hinj h0) with h | h
    · left
      rw [h, map_zero] at hx
      exact (hu.pow n).mul_left_eq_zero.mp hx.symm
    · right
      rw [h, map_zero] at hx'
      exact (hu.pow m).mul_left_eq_zero.mp hx'.symm
  exact NoZeroDivisors.to_isDomain _

variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- The actual normalization, as a `k`-algebra, is the chart localization. -/
def divRingAlgEquiv : DivRing E n ≃ₐ[k] Loc E n :=
  (AlgEquiv.ofRingEquiv (f := toNorm E n) (toNorm_algebraMap E n)).trans (chartEquiv E n).symm

/-- **Geometric integrality**: for every field `L/k`, `DivRing E n ⊗[k] L` is a domain. -/
theorem isDomain_divRing_tensor (L : Type*) [Field L] [Algebra k L] :
    IsDomain (DivRing E n ⊗[k] L) := by
  haveI := isDomain_tensor_coord E L
  haveI := isDomain_tensor_away (K := k) (L := L) (sElem E n) (sElem_ne_zero E n)
  exact ((Algebra.TensorProduct.comm k (DivRing E n) L).trans
    (Algebra.TensorProduct.congr AlgEquiv.refl (divRingAlgEquiv E n))).toMulEquiv.isDomain

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartGeometric
