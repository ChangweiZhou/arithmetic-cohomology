import RequestProject.Deligne.DerivNonZeroDivisor
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A06 M12: finite `k[x]`-algebras smooth of relative dimension one are torsion-free

`k` algebraically closed of characteristic zero, `A` finite over `k[x]` with
`RingHom.Locally (IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)`.
* `exists_eq_algebraMap`: roots in a domain of `g ≠ 0` are constants;
* `res_const`: the residue field at a prime containing `p(x) ≠ 0` is `k`;
* `isTorsionFree_of_locally`: `p(x) a = 0`, `a ≠ 0` gives an associated prime `P = Ann(b)` with
  residue field `k`; at `A_P`, `Ω` is free of rank one (base change from a standard smooth `A_s`),
  so `exists_der_unit` and `eq_zero_of_mul_eq_zero` force `b = 0` in `A_P`, a contradiction.
-/

noncomputable section
open Polynomial IsLocalRing
universe u
namespace ArithCoh.Deligne.A06.TF

variable {k : Type u} [Field k]

/-- A root in a domain of a nonzero polynomial over an algebraically closed field is a constant. -/
lemma exists_eq_algebraMap [IsAlgClosed k] {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    {g : k[X]} (hg : g ≠ 0) {d : D} (h : aeval d g = 0) : ∃ c : k, d = algebraMap k D c := by
  have e := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  rw [← e, map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd ((map_eq_zero_iff _ (algebraMap k D).injective).mp h) (leadingCoeff_ne_zero.mpr hg)
  · obtain ⟨c, -, hc⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
    exact ⟨c, by simpa [sub_eq_zero] using hc⟩

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]

lemma algebraMap_eq_aeval {B : Type u} [CommRing B] [Algebra k B] [Algebra k[X] B]
    [IsScalarTower k k[X] B] (p : k[X]) : algebraMap k[X] B p = aeval (algebraMap k[X] B X) p := by
  have := aeval_algHom_apply (IsScalarTower.toAlgHom k k[X] B) (X : k[X]) p
  rw [aeval_X_left_apply] at this
  exact this.symm

/-- **The residue field at a prime containing some `p(x) ≠ 0` is `k`** (`A` finite over `k[x]`,
`k` algebraically closed). -/
theorem res_const [IsAlgClosed k] [Module.Finite k[X] A] (P : Ideal A) [P.IsPrime] {p : k[X]}
    (hp : p ≠ 0) (hpP : algebraMap k[X] A p ∈ P) (a : A) : ∃ c : k, a - algebraMap k A c ∈ P := by
  let B := A ⧸ P
  have hpB : aeval (algebraMap k[X] B X) p = 0 := by
    rw [← algebraMap_eq_aeval, IsScalarTower.algebraMap_apply k[X] A B]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpP
  obtain ⟨c, hc⟩ := exists_eq_algebraMap hp hpB
  have hev : ∀ f : k[X], algebraMap k[X] B f = algebraMap k B (f.eval c) := by
    intro f
    rw [algebraMap_eq_aeval, hc, aeval_algebraMap_apply, coe_aeval_eq_eval]
  haveI : Algebra.IsIntegral k[X] B := Algebra.IsIntegral.of_finite k[X] B
  obtain ⟨g, hgm, hg⟩ := Algebra.IsIntegral.isIntegral (R := k[X]) (Ideal.Quotient.mk P a)
  have h0 : aeval (Ideal.Quotient.mk P a) (g.map (evalRingHom c)) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hg using 2
    exact RingHom.ext fun f => (hev f).symm
  obtain ⟨c', hc'⟩ := exists_eq_algebraMap ((hgm.map _).ne_zero) h0
  refine ⟨c', Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, hc', Ideal.Quotient.mk_algebraMap, sub_self]

variable [CharZero k] [IsAlgClosed k] [Module.Finite k[X] A]

/-- **A finite `k[x]`-algebra, smooth of relative dimension one over `k`, is torsion-free over
`k[x]`** (`k` algebraically closed of characteristic zero). An associated prime `P = Ann(b)`
containing `p(x) ≠ 0` has residue field `k`; at `A_P`, `Ω` is free of rank one, which gives a
derivation `D` and `t ∈ 𝔪` with `D t` a unit; then `t b = 0` forces `b = 0`. -/
theorem isTorsionFree_of_locally
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap k A)) :
    Module.IsTorsionFree k[X] A := by
  haveI : IsNoetherianRing A := isNoetherian_of_tower k[X] inferInstance
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun p a hpa => ?_
  by_contra! H
  obtain ⟨hp, ha⟩ := H
  obtain ⟨P, ⟨hP, b, rfl⟩, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A a ha
  have hpP : algebraMap k[X] A p ∈ (⊥ : Submodule A A).colon {b} :=
    hle (by rw [Submodule.mem_colon_singleton, smul_eq_mul, ← Algebra.smul_def, hpa]; rfl)
  have hres := res_const _ hp hpP
  obtain ⟨s, hs, hsm⟩ := (RingHom.locally_iff_finite _ _).mp h
  set P := (⊥ : Submodule A A).colon {b} with hPdef
  obtain ⟨t, hts, htP⟩ : ∃ t ∈ s, t ∉ P := by
    by_contra! H
    exact hP.ne_top (top_le_iff.mp (hs ▸ Ideal.span_le.mpr H))
  let S := Localization.Away t
  have hst := hsm t hts
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hst
  haveI : Algebra.IsStandardSmooth k S := hst.isStandardSmooth
  have hdisj : Disjoint ((Submonoid.powers t : Submonoid A) : Set A) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact htP (hP.mem_of_pow_mem n hn)
  let P' : Ideal S := P.map (algebraMap A S)
  haveI hP' : P'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) S P hP hdisj
  haveI : Nontrivial S := ⟨⟨0, 1, fun h => hP'.ne_top ((Ideal.eq_top_iff_one _).mpr (h ▸ P'.zero_mem))⟩⟩
  let R := Localization.AtPrime P'
  have hcomap : P'.comap (algebraMap A S) = P :=
    IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers t) S hP hdisj
  haveI hRP : IsLocalization P.primeCompl R := by
    have e : P.primeCompl = (P'.comap (algebraMap A S)).primeCompl := by
      ext x; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    rw [e]; exact (inferInstance : IsLocalization.AtPrime R (P'.comap (algebraMap A S)))
  -- a basis of `Ω_{R/k}` by base change from `Ω_{S/k}` (free of rank one)
  let bS := Module.Free.chooseBasis S Ω[S⁄k]
  have hrk := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := S) 1
  rw [Module.Free.rank_eq_card_chooseBasisIndex] at hrk
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex S Ω[S⁄k]) := by
    rw [← Cardinal.mk_ne_zero_iff, hrk]; exact one_ne_zero
  let bR := (KaehlerDifferential.isBaseChange_of_formallyEtale k S R).basis bS
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k S R, IsScalarTower.algebraMap_apply k A S]; rfl
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing P'.primeCompl R inferInstance
  have hmR : P.map (algebraMap A R) = maximalIdeal R := IsLocalization.AtPrime.map_eq_maximalIdeal P R
  -- the residue field of `R` is `k`
  have hresR : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R := by
    intro r
    obtain ⟨⟨a', s', hs'⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r
    obtain ⟨ca, hca⟩ := hres a'
    obtain ⟨cs, hcs⟩ := hres s'
    have hcs0 : cs ≠ 0 := by rintro rfl; rw [map_zero, sub_zero] at hcs; exact hs' hcs
    refine ⟨ca / cs, ?_⟩
    have hu : IsUnit (algebraMap A R s' * algebraMap k R cs) :=
      (IsLocalization.map_units R (⟨s', hs'⟩ : P.primeCompl)).mul ((IsUnit.mk0 _ hcs0).map _)
    have hmem : algebraMap A R (algebraMap k A cs * (a' - algebraMap k A ca) -
        algebraMap k A ca * (s' - algebraMap k A cs)) ∈ maximalIdeal R := by
      rw [← hmR]
      exact Ideal.mem_map_of_mem _ (sub_mem (P.mul_mem_left _ hca) (P.mul_mem_left _ hcs))
    have key : (IsLocalization.mk' R a' (⟨s', hs'⟩ : P.primeCompl) - algebraMap k R (ca / cs)) *
        (algebraMap A R s' * algebraMap k R cs) = algebraMap A R (algebraMap k A cs *
          (a' - algebraMap k A ca) - algebraMap k A ca * (s' - algebraMap k A cs)) := by
      have h1 := IsLocalization.mk'_spec R a' (⟨s', hs'⟩ : P.primeCompl)
      have h2 : algebraMap k R (ca / cs) * algebraMap k R cs = algebraMap k R ca := by
        rw [← map_mul, div_mul_cancel₀ _ hcs0]
      simp only [map_sub, map_mul, ← IsScalarTower.algebraMap_apply] at h1 ⊢
      linear_combination algebraMap k R cs * h1 - algebraMap A R s' * h2
    rw [← key] at hmem
    exact ((maximalIdeal.isMaximal R).isPrime.mem_or_mem hmem).resolve_right
      (fun H => (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ H hu))
  obtain ⟨D, t0, ht0, hu0⟩ := exists_der_unit hresR bR i
  have hle' : maximalIdeal R ≤ (⊥ : Submodule R R).colon {algebraMap A R b} := by
    rw [← hmR, Ideal.map_le_iff_le_comap]
    intro q hq
    have hq' : q • b ∈ (⊥ : Submodule A A) := Submodule.mem_colon_singleton.mp hq
    rw [smul_eq_mul, Submodule.mem_bot] at hq'
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul, hq', map_zero]
    exact Submodule.zero_mem _
  have hb' : t0 * algebraMap A R b = 0 := by
    have := Submodule.mem_colon_singleton.mp (hle' ht0)
    rwa [smul_eq_mul, Submodule.mem_bot] at this
  have hb0 := eq_zero_of_mul_eq_zero D t0 ht0 hu0 hb'
  obtain ⟨⟨m, hm⟩, hmb⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl R b).mp hb0
  exact hm (Submodule.mem_colon_singleton.mpr (by rw [smul_eq_mul, Submodule.mem_bot]; exact hmb))

end ArithCoh.Deligne.A06.TF
