import FaltingsRRResidueDualityKoszul
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Finite residue duality, part 4: the diagonal determinant is a free generator on the fibre

Let `C` be an Artinian `Λ`-algebra with a retraction `μ : C → Λ`, presented as
`ψ : Λ[X_σ] ↠ C` with kernel inside `(f_1, …, f_n)`, and let `f = T · (X - x)` where
`x = μ ψ X`.  Then `λ ↦ λ · ψ(det T)` is injective on `Λ`.

Applied with `Λ = B̄`, `C = B̄ ⊗_k B̄` (`B̄` the special fibre of a complete intersection), this
is the statement that the diagonal element `δ̄` is a free generator — the input that upgrades
the easy half of finite residue duality to an equality.

Proof: Artinian ⇒ `I^N = I^{N+1}` for `I = (ψ(X - x))`; Nakayama gives `r ≡ 1 (mod I)` with
`r I^N = 0`; lifting `r` to `u` gives `u (X - x)^{N+1} ∈ (f)` with `u(x) = 1`, and the socle
lemma `eq_zero_of_smul_det_mem` (with the Koszul exactness of `X - x`) concludes.
-/

noncomputable section
set_option autoImplicit false
open Matrix

namespace ArithCoh.Faltings.ResidueDuality

variable {Λ C : Type*} [CommRing Λ] [CommRing C] [Algebra Λ C]
  {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

/-- Nakayama in an Artinian ring: an ideal `I` admits `r ≡ 1 (mod I)` killing a power of `I`. -/
theorem exists_sub_one_mem_mul_pow_eq_zero [IsArtinianRing C] (I : Ideal C) :
    ∃ (N : ℕ) (r : C), r - 1 ∈ I ∧ ∀ z ∈ I ^ N, r * z = 0 := by
  let F : ℕ →o (Ideal C)ᵒᵈ := ⟨fun k => OrderDual.toDual (I ^ k), fun a b h =>
    Ideal.pow_le_pow_right h⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes F
  have hst : I ^ N = I ^ (N + 1) := congrArg OrderDual.ofDual (hN (N + 1) (Nat.le_succ N))
  have hle : I ^ N ≤ I • I ^ N := by
    rw [Ideal.smul_eq_mul, ← pow_succ']
    exact hst.le
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (I ^ N) (IsNoetherian.noetherian _) hle
  exact ⟨N, r, hr, fun z hz => hr0 z hz⟩

/-- **The diagonal determinant is a free generator (fibre form).** -/
theorem eq_zero_of_smul_psi_det [IsArtinianRing C]
    (ψ : MvPolynomial σ Λ →ₐ[Λ] C) (hψ : Function.Surjective ψ) (μ : C →ₐ[Λ] Λ)
    (e : ι ≃ σ) (f : ι → MvPolynomial σ Λ)
    (hker : RingHom.ker ψ ≤ Ideal.span (Set.range f))
    (x : σ → Λ) (hx : ∀ s, μ (ψ (MvPolynomial.X s)) = x s)
    (T : Matrix ι ι (MvPolynomial σ Λ))
    (hT : T *ᵥ (fun j => MvPolynomial.X (e j) - MvPolynomial.C (x (e j))) = f)
    (l : Λ) (hl : algebraMap Λ C l * ψ T.det = 0) : l = 0 := by
  classical
  set y : ι → MvPolynomial σ Λ := fun j => MvPolynomial.X (e j) - MvPolynomial.C (x (e j))
    with hydef
  have hμψ : ∀ p : MvPolynomial σ Λ, μ (ψ p) = MvPolynomial.aeval x p := by
    intro p
    have : (μ.comp ψ) = MvPolynomial.aeval x := MvPolynomial.algHom_ext fun s => by
      simp [hx]
    exact congrArg (fun F : MvPolynomial σ Λ →ₐ[Λ] Λ => F p) this
  -- Nakayama on `I = (ψ y)`
  obtain ⟨N, r, hr1, hr0⟩ :=
    exists_sub_one_mem_mul_pow_eq_zero (Ideal.span (Set.range fun j => ψ (y j)))
  obtain ⟨u, rfl⟩ := hψ r
  have hμI : ∀ z ∈ Ideal.span (Set.range fun j => ψ (y j)), μ z = 0 := by
    intro z hz
    obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hz
    simp only [map_sum, map_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hμψ (y j)]
    simp [y]
  have hu1 : MvPolynomial.aeval x u = 1 := by
    have := hμI _ hr1
    rw [map_sub, map_one, hμψ, sub_eq_zero] at this
    exact this
  have hu : ∀ j, u * y j ^ (N + 1) ∈ Ideal.span (Set.range f) := by
    intro j
    apply hker
    rw [RingHom.mem_ker]
    have hmem : ψ (y j) ^ N ∈ Ideal.span (Set.range fun j => ψ (y j)) ^ N :=
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) N
    have h0 := hr0 _ hmem
    change ψ (u * y j ^ (N + 1)) = 0
    rw [map_mul, map_pow, pow_succ, ← mul_assoc, h0, zero_mul]
  -- Koszul exactness of `y`
  have hkos : KoszulExact (MvPolynomial σ Λ) y :=
    KoszulExact.of_equiv (RingEquiv.refl _) e.symm _ y (fun s => by simp [y])
      (koszulExact_X_sub_C Λ x)
  -- the comparison map `Φ`
  let Φ : MvPolynomial σ Λ →ₐ[Λ] MvPolynomial ι Λ :=
    (MvPolynomial.rename e.symm).comp (translateEquiv Λ x).symm.toAlgHom
  have hΦ : ∀ j, Φ (y j) = MvPolynomial.X j := by
    intro j
    simp [Φ, y, translateEquiv_symm_apply]
  have hcc : ∀ p, MvPolynomial.constantCoeff (Φ p) = MvPolynomial.eval x p := by
    intro p
    simp only [Φ, AlgHom.comp_apply, MvPolynomial.constantCoeff_rename]
    exact constantCoeff_translate_symm Λ x p
  have hΦu : IsUnit (MvPolynomial.constantCoeff (Φ u)) := by
    have h1 : MvPolynomial.eval x u = 1 := by
      rw [← MvPolynomial.coe_aeval_eq_eval]; exact hu1
    rw [hcc, h1]; exact isUnit_one
  have hΦ1 : IsUnit (MvPolynomial.constantCoeff (Φ 1)) := by simp
  refine eq_zero_of_smul_det_mem (Λ := Λ) y f T hT hkos N u hu Φ hΦ hΦu 1 hΦ1 l ?_
  apply hker
  rw [RingHom.mem_ker, map_mul, map_mul, map_one, mul_one]
  change algebraMap Λ C l * ψ T.det = 0 at hl
  rw [← hl]
  congr 1
  exact ψ.commutes l

end ArithCoh.Faltings.ResidueDuality
