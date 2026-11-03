import RequestProject.Deligne.FRR.PlaceDegreeSums

/-! # Arakelov divisors on `Spec O_F` and their pullback (FRR rows A05, X03, Z17)

An Arakelov divisor on `Spec O_F` has integer coefficients `n_p` at the nonzero primes and
real coefficients `a_w` at the infinite places. Its degree is
`deg D = Σ_p n_p log N p + Σ_w mult w · a_w`, Faltings' normalization with `ε_w = mult w`.
This is the degree of `Ô(D)` restricted to a horizontal curve, as in A05 (p. 389).

* `arakelovPullback K K'`: `p ↦ Σ_{P | p} e_P P` and `a'_{w'} = a_{w'|K}`.
* **`arakelovDegree_pullback`**: `deg_{K'}(π^* D) = [K' : K] · deg_K D`.

This is base change `O_K → O_{K'}` for metrized line bundles on an arithmetic curve: A05 and
X03 in rank one, in divisor form. It is also the identity `(φ^*L, E') = μ (L, E)` behind Z17.
-/

open NumberField Module

namespace ArithCoh.Deligne.FRR

variable (K K' : Type*) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

open IsDedekindDomain Ideal InfinitePlace

variable (F : Type*) [Field F] [NumberField F]

/-- An Arakelov divisor on `Spec O_F`: integer coefficients at the nonzero primes and real
coefficients at the infinite places. -/
abbrev ArakelovDivisor : Type _ := (HeightOneSpectrum (𝓞 F) →₀ ℤ) × (InfinitePlace F → ℝ)

/-- The finite part of the degree, `Σ_p n_p log N p`. -/
noncomputable def arakelovFiniteDegree : (HeightOneSpectrum (𝓞 F) →₀ ℤ) →+ ℝ :=
  Finsupp.liftAddHom fun p =>
    (AddMonoidHom.mulRight (Real.log (absNorm p.asIdeal : ℝ))).comp (Int.castAddHom ℝ)

/-- The infinite part of the degree, `Σ_w mult w · a_w`. -/
noncomputable def arakelovInfiniteDegree : (InfinitePlace F → ℝ) →+ ℝ where
  toFun a := ∑ w, (mult w : ℝ) * a w
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

/-- The Arakelov degree `deg D = Σ_p n_p log N p + Σ_w mult w · a_w`. -/
noncomputable def arakelovDegree : ArakelovDivisor F →+ ℝ :=
  (arakelovFiniteDegree F).comp (AddMonoidHom.fst _ _) +
    (arakelovInfiniteDegree F).comp (AddMonoidHom.snd _ _)

theorem arakelovFiniteDegree_single (p : HeightOneSpectrum (𝓞 F)) (z : ℤ) :
    arakelovFiniteDegree F (Finsupp.single p z) = (z : ℝ) * Real.log (absNorm p.asIdeal : ℝ) := by
  simp [arakelovFiniteDegree]

variable {F}

/-- A prime of `O_{K'}` above `p`, as a point of `HeightOneSpectrum`. -/
def primeAbove (p : HeightOneSpectrum (𝓞 K)) (P : primesOverFinset p.asIdeal (𝓞 K')) :
    HeightOneSpectrum (𝓞 K') :=
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  have hP : P.1 ∈ primesOver p.asIdeal (𝓞 K') :=
    (mem_primesOverFinset_iff p.ne_bot _).mp P.2
  haveI : P.1.LiesOver p.asIdeal := hP.2
  ⟨P.1, hP.1, ne_bot_of_liesOver_of_ne_bot p.ne_bot P.1⟩

/-- The pullback `Σ_{P | p} e_P · P` of a prime `p`. -/
noncomputable def primePullback (p : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 K') →₀ ℤ :=
  ∑ P : primesOverFinset p.asIdeal (𝓞 K'),
    Finsupp.single (primeAbove K K' p P)
      (ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p.asIdeal P.1 : ℤ)

/-- Pullback of finite parts. -/
noncomputable def arakelovFinitePullback :
    (HeightOneSpectrum (𝓞 K) →₀ ℤ) →+ (HeightOneSpectrum (𝓞 K') →₀ ℤ) :=
  Finsupp.liftAddHom fun p => (zmultiplesHom _ (primePullback K K' p))

/-- Pullback of infinite parts: `a'_{w'} = a_{w'|K}`. -/
def arakelovInfinitePullback : (InfinitePlace K → ℝ) →+ (InfinitePlace K' → ℝ) where
  toFun a w := a (w.comap (algebraMap K K'))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pullback of Arakelov divisors along `Spec O_{K'} → Spec O_K`. -/
noncomputable def arakelovPullback : ArakelovDivisor K →+ ArakelovDivisor K' :=
  ((arakelovFinitePullback K K').comp (AddMonoidHom.fst _ _)).prod
    ((arakelovInfinitePullback K K').comp (AddMonoidHom.snd _ _))

theorem arakelovFiniteDegree_primePullback (p : HeightOneSpectrum (𝓞 K)) :
    arakelovFiniteDegree K' (primePullback K K' p) =
      (finrank K K' : ℝ) * Real.log (absNorm p.asIdeal : ℝ) := by
  haveI : p.asIdeal.IsMaximal := p.isMaximal
  rw [primePullback, map_sum, ← sum_ramificationIdx_mul_log_absNorm p.asIdeal p.ne_bot,
    ← Finset.sum_coe_sort (primesOverFinset p.asIdeal (𝓞 K'))]
  refine Fintype.sum_congr _ _ fun P => ?_
  rw [arakelovFiniteDegree_single]
  push_cast
  rfl

theorem arakelovFiniteDegree_pullback (D : HeightOneSpectrum (𝓞 K) →₀ ℤ) :
    arakelovFiniteDegree K' (arakelovFinitePullback K K' D) =
      (finrank K K' : ℝ) * arakelovFiniteDegree K D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, hD, hE, mul_add]
  | single p z =>
    simp only [arakelovFinitePullback, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      map_zsmul, arakelovFiniteDegree_primePullback, arakelovFiniteDegree_single, zsmul_eq_mul]
    ring

theorem arakelovInfiniteDegree_pullback (a : InfinitePlace K → ℝ) :
    arakelovInfiniteDegree K' (arakelovInfinitePullback K K' a) =
      (finrank K K' : ℝ) * arakelovInfiniteDegree K a := by
  classical
  simp only [arakelovInfiniteDegree, arakelovInfinitePullback, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  rw [← Finset.sum_fiberwise Finset.univ (fun w : InfinitePlace K' => w.comap (algebraMap K K')),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (g := fun w => (mult w : ℝ) * a v)
      (fun w hw => by rw [(Finset.mem_filter.mp hw).2]), ← Finset.sum_mul]
  have h := sum_mult_comap_eq (K' := K') v
  rw [← mul_assoc]
  congr 1
  exact_mod_cast h

/-- **Base change of the Arakelov degree.** `deg_{K'}(π^* D) = [K' : K] · deg_K D`. -/
theorem arakelovDegree_pullback (D : ArakelovDivisor K) :
    arakelovDegree K' (arakelovPullback K K' D) = (finrank K K' : ℝ) * arakelovDegree K D := by
  simp only [arakelovDegree, arakelovPullback, AddMonoidHom.add_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, AddMonoidHom.prod_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
    arakelovFiniteDegree_pullback, arakelovInfiniteDegree_pullback, mul_add]

end ArithCoh.Deligne.FRR
