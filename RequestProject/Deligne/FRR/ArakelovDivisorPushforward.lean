import RequestProject.Deligne.FRR.ArakelovDivisorPullback

/-! # Pushforward of Arakelov divisors on `Spec O_{K'} → Spec O_K` (FRR rows A05, Z17)

* `arakelovPushforward K K'`: `P ↦ f_P · (P ∩ O_K)` and `a_v = Σ_{w | v} (mult w / mult v) a'_w`.
* **`arakelovDegree_pushforward`**: `deg_K(π_* D') = deg_{K'} D'`.
* **`arakelovPushforward_pullback`**: `π_* π^* D = [K' : K] · D`.

These give the projection formula on the arithmetic curve:
`deg_{K'}(π^* D) = deg_K(π_* π^* D) = [K' : K] · deg_K D`.
-/

open NumberField Module IsDedekindDomain Ideal InfinitePlace

namespace ArithCoh.Deligne.FRR

variable (K K' : Type*) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

/-- The prime of `O_K` under a prime `P` of `O_{K'}`. -/
def primeUnder (P : HeightOneSpectrum (𝓞 K')) : HeightOneSpectrum (𝓞 K) :=
  ⟨P.asIdeal.under (𝓞 K), inferInstance, under_ne_bot (𝓞 K) P.ne_bot⟩

/-- Pushforward of finite parts: `P ↦ f_P · (P ∩ O_K)`. -/
noncomputable def arakelovFinitePushforward :
    (HeightOneSpectrum (𝓞 K') →₀ ℤ) →+ (HeightOneSpectrum (𝓞 K) →₀ ℤ) :=
  Finsupp.liftAddHom fun P => zmultiplesHom _
    (Finsupp.single (primeUnder K K' P) ((primeUnder K K' P).asIdeal.inertiaDeg P.asIdeal : ℤ))

open scoped Classical in
/-- Pushforward of infinite parts: `a_v = Σ_{w | v} (mult w / mult v) · a'_w`. -/
noncomputable def arakelovInfinitePushforward :
    (InfinitePlace K' → ℝ) →+ (InfinitePlace K → ℝ) where
  toFun a v := ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K' =>
    w.comap (algebraMap K K') = v), ((mult w : ℝ) / mult v) * a w
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add, Finset.sum_add_distrib]

/-- Pushforward of Arakelov divisors along `Spec O_{K'} → Spec O_K`. -/
noncomputable def arakelovPushforward : ArakelovDivisor K' →+ ArakelovDivisor K :=
  ((arakelovFinitePushforward K K').comp (AddMonoidHom.fst _ _)).prod
    ((arakelovInfinitePushforward K K').comp (AddMonoidHom.snd _ _))

theorem arakelovFiniteDegree_pushforward (D : HeightOneSpectrum (𝓞 K') →₀ ℤ) :
    arakelovFiniteDegree K (arakelovFinitePushforward K K' D) = arakelovFiniteDegree K' D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE]
  | single P z =>
    simp only [arakelovFinitePushforward, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      map_zsmul, arakelovFiniteDegree_single, zsmul_eq_mul]
    have hN := absNorm_eq_pow_inertiaDeg_of_liesOver P.asIdeal (P.asIdeal.under (𝓞 K))
      inferInstance (under_ne_bot (𝓞 K) P.ne_bot)
    rw [hN, Nat.cast_pow, Real.log_pow]
    simp only [primeUnder]
    push_cast
    ring

theorem arakelovInfiniteDegree_pushforward (a : InfinitePlace K' → ℝ) :
    arakelovInfiniteDegree K (arakelovInfinitePushforward K K' a) =
      arakelovInfiniteDegree K' a := by
  classical
  simp only [arakelovInfiniteDegree, arakelovInfinitePushforward, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace K' => w.comap (algebraMap K K'))
    (fun w => (mult w : ℝ) * a w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  field_simp [mult_coe_ne_zero (w := v)]

/-- **Pushforward preserves the degree.** `deg_K(π_* D') = deg_{K'} D'`. -/
theorem arakelovDegree_pushforward (D : ArakelovDivisor K') :
    arakelovDegree K (arakelovPushforward K K' D) = arakelovDegree K' D := by
  simp only [arakelovDegree, arakelovPushforward, AddMonoidHom.add_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    arakelovFiniteDegree_pushforward, arakelovInfiniteDegree_pushforward]

theorem primeUnder_primeAbove (p : HeightOneSpectrum (𝓞 K))
    (P : primesOverFinset p.asIdeal (𝓞 K')) : primeUnder K K' (primeAbove K K' p P) = p := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  have hP : P.1 ∈ primesOver p.asIdeal (𝓞 K') :=
    (mem_primesOverFinset_iff p.ne_bot _).mp P.2
  haveI : P.1.LiesOver p.asIdeal := hP.2
  apply HeightOneSpectrum.ext
  exact (over_def P.1 p.asIdeal).symm

theorem arakelovFinitePushforward_pullback (D : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    arakelovFinitePushforward K K' (arakelovFinitePullback K K' D) = (finrank K K' : ℤ) • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE, smul_add]
  | single p z =>
    haveI : p.asIdeal.IsMaximal := p.isMaximal
    simp only [arakelovFinitePullback, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      map_zsmul, primePullback, map_sum]
    have hterm : ∀ P : primesOverFinset p.asIdeal (𝓞 K'),
        arakelovFinitePushforward K K' (Finsupp.single (primeAbove K K' p P)
          (ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p.asIdeal P.1 : ℤ)) =
        Finsupp.single p ((ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p.asIdeal P.1 *
          p.asIdeal.inertiaDeg P.1 : ℕ) : ℤ) := by
      intro P
      rw [arakelovFinitePushforward, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
        primeUnder_primeAbove, Finsupp.smul_single, smul_eq_mul]
      push_cast
      rfl
    rw [Fintype.sum_congr _ _ hterm, ← Finsupp.single_finset_sum,
      Finset.sum_coe_sort (primesOverFinset p.asIdeal (𝓞 K'))
        (fun P => ((ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p.asIdeal P *
          p.asIdeal.inertiaDeg P : ℕ) : ℤ)),
      ← Nat.cast_sum, sum_ramification_inertia (𝓞 K') K K' p.ne_bot, Finsupp.smul_single,
      Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]

theorem arakelovInfinitePushforward_pullback (a : InfinitePlace K → ℝ) :
    arakelovInfinitePushforward K K' (arakelovInfinitePullback K K' a) = (finrank K K' : ℝ) • a := by
  classical
  ext v
  simp only [arakelovInfinitePushforward, arakelovInfinitePullback, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (g := fun w => (mult w : ℝ) / mult v * a v)
      (fun w hw => by rw [(Finset.mem_filter.mp hw).2]), ← Finset.sum_mul, ← Finset.sum_div]
  have h := sum_mult_comap_eq (K' := K') v
  have h' : (∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K' =>
      w.comap (algebraMap K K') = v), (mult w : ℝ)) = (finrank K K' : ℝ) * mult v := by
    exact_mod_cast h
  rw [h']
  field_simp [mult_coe_ne_zero (w := v)]

/-- `π_* π^* D = [K' : K] · D`. -/
theorem arakelovPushforward_pullback (D : ArakelovDivisor K) :
    arakelovPushforward K K' (arakelovPullback K K' D) = (finrank K K' : ℤ) • D := by
  ext1
  · exact arakelovFinitePushforward_pullback K K' D.1
  · simp only [arakelovPushforward, arakelovPullback, AddMonoidHom.prod_apply,
      AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
      Prod.smul_snd, arakelovInfinitePushforward_pullback]
    ext v
    simp

end ArithCoh.Deligne.FRR
