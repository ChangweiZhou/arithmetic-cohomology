import Mathlib.RingTheory.DedekindDomain.Different

/-! # Trace duals: twisting by invertible ideals and `Hom_A(M, A)` (worker wF1, Z15 `hdual`)

Setting of Mathlib's `Submodule.traceDual` (`L` a field over `K`).
* **`zd_traceDual_mul`**: `(I·M)ᵛ = J·Mᵛ` whenever `I·J = 1` (`J = I⁻¹`), for `B`-submodules of `L`.
  With `M = B` this is `O(D)ᵛ = O(−D)·Bᵛ`: the trace dual of an invertible fractional ideal is the
  inverse ideal times the inverse different (only invertibility of `I` is used).
* `zdTrHom`, **`zdTrHom_bijective`**, **`zdTrEquiv`**: for `M = Σ A·bᵢ` with `b` a `K`-basis of `L`
  (`L/K` finite separable, `A → K` injective), `Mᵛ ≃ₗ[A] Hom_A(M, A)`, `y ↦ (m ↦ Tr_{L/K}(y m))`
  (`zdTrEquiv_spec`).
-/

noncomputable section
set_option autoImplicit false
open Module Submodule
namespace ArithCoh.Deligne.FRR

section Twist
variable (A K : Type*) {L B : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra B L] [Algebra A B] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

/-- **Twisting the trace dual by an invertible ideal**: `(I·M)ᵛ = I⁻¹·Mᵛ` (`I·J = 1`). -/
theorem zd_traceDual_mul (I J M : Submodule B L) (hIJ : I * J = 1) :
    traceDual A K (I * M) = J * traceDual A K M := by
  apply le_antisymm
  · have h1 : I * traceDual A K (I * M) ≤ traceDual A K M := by
      rw [mul_comm]; exact le_traceDual_mul_iff.mp le_rfl
    calc traceDual A K (I * M) = (J * I) * traceDual A K (I * M) := by
          rw [mul_comm J I, hIJ, one_mul]
      _ = J * (I * traceDual A K (I * M)) := mul_assoc _ _ _
      _ ≤ J * traceDual A K M := mul_le_mul_left' h1 _
  · refine le_traceDual_mul_iff.mpr ?_
    calc J * traceDual A K M * I = (I * J) * traceDual A K M := by
          rw [mul_comm (J * _) I, mul_assoc]
      _ ≤ traceDual A K M := by rw [hIJ, one_mul]

end Twist

section Hom
variable {A K L : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K]
  [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L]

theorem zd_mem_traceDual_exists {M : Submodule A L} (y : traceDual A K M) (m : M) :
    ∃ a : A, algebraMap A K a = Algebra.trace K L (y.1 * m.1) := by
  obtain ⟨a, ha⟩ := (mem_traceDual.mp y.2) m.1 m.2
  exact ⟨a, ha⟩

/-- The functional `m ↦ Tr(y m) ∈ A` of `y ∈ Mᵛ`. -/
def zdTrFun {M : Submodule A L} (y : traceDual A K M) : Module.Dual A M where
  toFun m := (zd_mem_traceDual_exists y m).choose
  map_add' m n := FaithfulSMul.algebraMap_injective A K (by
    rw [map_add, (zd_mem_traceDual_exists y _).choose_spec, (zd_mem_traceDual_exists y m).choose_spec,
      (zd_mem_traceDual_exists y n).choose_spec, Submodule.coe_add, mul_add, map_add])
  map_smul' a m := FaithfulSMul.algebraMap_injective A K (by
    have h1 := (zd_mem_traceDual_exists y (a • m)).choose_spec
    have h2 := (zd_mem_traceDual_exists y m).choose_spec
    refine h1.trans ?_
    rw [RingHom.id_apply, smul_eq_mul, (algebraMap A K).map_mul, h2, Submodule.coe_smul,
      mul_smul_comm, ← algebraMap_smul K a, map_smul, smul_eq_mul])

theorem zdTrFun_spec {M : Submodule A L} (y : traceDual A K M) (m : M) :
    algebraMap A K (zdTrFun y m) = Algebra.trace K L (y.1 * m.1) :=
  (zd_mem_traceDual_exists y m).choose_spec

/-- `y ↦ (m ↦ Tr(y m))` as an `A`-linear map `Mᵛ → Hom_A(M, A)`. -/
def zdTrHom (M : Submodule A L) : traceDual A K M →ₗ[A] Module.Dual A M where
  toFun := zdTrFun
  map_add' y z := LinearMap.ext fun m => FaithfulSMul.algebraMap_injective A K (by
    rw [LinearMap.add_apply, map_add, zdTrFun_spec, zdTrFun_spec, zdTrFun_spec,
      Submodule.coe_add, add_mul, map_add])
  map_smul' a y := LinearMap.ext fun m => FaithfulSMul.algebraMap_injective A K (by
    rw [LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, map_mul, zdTrFun_spec, zdTrFun_spec,
      Submodule.coe_smul, smul_mul_assoc, ← IsScalarTower.algebraMap_smul K, map_smul, smul_eq_mul])

theorem zdTrHom_spec (M : Submodule A L) (y : traceDual A K M) (m : M) :
    algebraMap A K (zdTrHom M y m) = Algebra.trace K L (y.1 * m.1) := zdTrFun_spec y m

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **`Hom_A(M, A) ≅ Mᵛ` by the trace pairing**, for `M` the `A`-span of a `K`-basis of `L`. -/
theorem zdTrHom_bijective (M : Submodule A L) (b : Basis ι K L)
    (hb : M = span A (Set.range b)) : Function.Bijective (zdTrHom (K := K) M) := by
  have hbM : ∀ i, b i ∈ M := fun i => hb ▸ subset_span ⟨i, rfl⟩
  constructor
  · intro y z hyz
    apply Subtype.ext
    apply b.traceDual.repr.injective
    refine Finsupp.ext fun i => ?_
    rw [Basis.traceDual_repr_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, ← zdTrHom_spec M y ⟨b i, hbM i⟩, ← zdTrHom_spec M z ⟨b i, hbM i⟩, hyz]
  · intro φ
    have hdual := traceDual_span_of_basis A M b (by rw [Submodule.restrictScalars_self]; exact hb)
    let y : L := ∑ i, φ ⟨b i, hbM i⟩ • b.traceDual i
    have hy : y ∈ traceDual A K M := by
      have : y ∈ (traceDual A K M).restrictScalars A := by
        rw [hdual]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩)
      exact this
    refine ⟨⟨y, hy⟩, ?_⟩
    have key : ∀ m (hm : m ∈ M), algebraMap A K (zdTrHom M ⟨y, hy⟩ ⟨m, hm⟩) =
        algebraMap A K (φ ⟨m, hm⟩) := by
      intro m hm
      rw [zdTrHom_spec]
      have hm' : m ∈ span A (Set.range b) := hb ▸ hm
      induction hm' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have hs : ∀ i, Algebra.trace K L ((φ ⟨b i, hbM i⟩ • b.traceDual i) * b j) =
            algebraMap A K (φ ⟨b i, hbM i⟩) * (if j = i then 1 else 0) := fun i => by
          rw [smul_mul_assoc, ← algebraMap_smul K (φ ⟨b i, hbM i⟩), map_smul,
            Basis.trace_traceDual_mul, smul_eq_mul]
        simp only [y, Finset.sum_mul, map_sum, hs, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
      | zero =>
        simp only [mul_zero, map_zero]
        rw [show (⟨0, hm⟩ : M) = 0 from rfl, map_zero, map_zero]
      | add x z hx hz ihx ihz =>
        rw [mul_add, map_add, ihx (hb ▸ mem_span.mpr fun p hp => (mem_span.mp hx) p hp),
          ihz (hb ▸ mem_span.mpr fun p hp => (mem_span.mp hz) p hp), ← map_add,
          ← LinearMap.map_add]
        rfl
      | smul a x hx ih =>
        rw [mul_smul_comm, ← IsScalarTower.algebraMap_smul K, map_smul,
          ih (hb ▸ mem_span.mpr fun p hp => (mem_span.mp hx) p hp), smul_eq_mul, ← map_mul,
          ← smul_eq_mul, ← LinearMap.map_smul]
        rfl
    exact LinearMap.ext fun ⟨m, hm⟩ => FaithfulSMul.algebraMap_injective A K (key m hm)

/-- **`Mᵛ ≃ₗ[A] Hom_A(M, A)`**, `y ↦ (m ↦ Tr_{L/K}(y m))`. -/
def zdTrEquiv (M : Submodule A L) (b : Basis ι K L) (hb : M = span A (Set.range b)) :
    traceDual A K M ≃ₗ[A] Module.Dual A M :=
  LinearEquiv.ofBijective (zdTrHom M) (zdTrHom_bijective M b hb)

theorem zdTrEquiv_spec (M : Submodule A L) (b : Basis ι K L) (hb : M = span A (Set.range b))
    (y : traceDual A K M) (m : M) :
    algebraMap A K (zdTrEquiv M b hb y m) = Algebra.trace K L (y.1 * m.1) := zdTrHom_spec M y m

end Hom
end ArithCoh.Deligne.FRR
