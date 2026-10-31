import FaltingsHodgeIndex
import FaltingsHodgeIndexSignatureCore
import FaltingsHodgeFibreConnectedDischarge
import FaltingsHodgeVerticalSplit

/-! # Faltings 1984, Theorem 4(d): the count of minus signs (row H09)

"The signature of the intersection form has one plus sign. The number of minus signs is
Σ_{v ∈ S} ((number of components of F_v) − 1) + (rank of Jac(X)(K)) + 1." (p.408)

The plus sign is `faltingsHodge_theorem4d_one_plus` (FaltingsHodgeIndex). Here, for a finite set
S of finite places containing every reducible fibre, with
m = Σ_{v ∈ S} (#components(F_v) − 1) + rank Pic⁰(X_K) + 1:

* `faltingsHodge_theorem4d_minus_lower`: some m divisors have a negative definite Gram form
  (the components of the F_v with one dropped per fibre — 4(a) with radical ℝ·F_v —, divisors
  D'_i ⟂ V whose classes are independent in Jac(X_K)(K) — 4(c), ĥ positive definite —, and
  K_X + tF_w for t ≪ 0);
* `faltingsHodge_theorem4d_minus_upper`: no m + 1 divisors do, because every divisor is
  numerically a real combination of those m together with F_w — this is "our claim is an easy
  consequence" of p.409–410: numerically trivial classes are torsion (H11), Jac(X_K)(K) has
  finite rank (H12), fibres are numerically proportional, principal divisors are numerically
  trivial (M5b), and one plus sign.
* `faltingsHodge_theorem4d`: both together with the plus sign.

Inputs of `faltingsHodge_theorem4d` (all from `FaltingsHodgeIndexInput` or existing named
Props): H05, H06, H07, H12, the irreducibility of the fibres outside S, M5b
(`ArakelovPrincipalHorizontalBalance`), the genus g ≥ 2. It is stated for the ACTUAL fibres
`faltingsHodgeActualFibre X` (= `RR.actualRRFibreHodgeInput`); the fibre degree is proved
(`faltingsHodgeFibreDegreeActual_holds`) and the vertical split follows from it and the
irreducibility outside S (`faltingsHodgeVerticalSplit_of_fibreDegree`), so neither is a premise.
The lemmas `…_minus_lower`/`…_minus_upper` stay generic in the fibre input `F` (with the vertical
split and the numerical proportionality of each `F_v` to a fibre as premises).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.Arithmetic
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)
  (F : ∀ v : HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput X.C₀ X.regular X.dim v)

local instance faltingsHodgeSignatureTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

/-! ### The vertical part -/

/-- One dropped component of F_v (none if F_v has no component). -/
def faltingsHodgeDrop (v : HeightOneSpectrum (𝓞 K)) : Finset (RR.Prime X.C₀) :=
  if h : (F v).components.Nonempty then {h.choose} else ∅

theorem faltingsHodgeDrop_subset (v : HeightOneSpectrum (𝓞 K)) :
    faltingsHodgeDrop X F v ⊆ (F v).components := by
  unfold faltingsHodgeDrop
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr h.choose_spec
  · exact Finset.empty_subset _

theorem faltingsHodgeDrop_card (v : HeightOneSpectrum (𝓞 K)) :
    ((F v).components \ faltingsHodgeDrop X F v).card = (F v).components.card - 1 := by
  rw [Finset.card_sdiff_of_subset (faltingsHodgeDrop_subset X F v)]
  unfold faltingsHodgeDrop
  split_ifs with h
  · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; rfl

/-- The index of the components of F_v, v ∈ S, with one dropped per fibre. -/
abbrev FaltingsHodgeCompIndex (S : Finset (HeightOneSpectrum (𝓞 K))) : Type :=
  Σ v : S, {c : (F v.1).components // c.1 ∉ faltingsHodgeDrop X F v.1}

/-- The corresponding vertical primes. -/
def faltingsHodgeComp (S : Finset (HeightOneSpectrum (𝓞 K))) :
    FaltingsHodgeCompIndex X F S → RR.Divisor X.C₀ :=
  fun x => finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1.1

theorem faltingsHodgeCompIndex_card (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Fintype.card (FaltingsHodgeCompIndex X F S) =
      ∑ v ∈ S, ((F v).components.card - 1) := by
  rw [Fintype.card_sigma]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← faltingsHodgeDrop_card X F v.1, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun c => ⟨c.1.1, Finset.mem_sdiff.mpr ⟨c.1.2, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, (Finset.mem_sdiff.mp c.2).1⟩, (Finset.mem_sdiff.mp c.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- 4(a) with radical ℝ·F_v: the components of one fibre minus the dropped one are negative
definite. -/
theorem faltingsHodge_fibre_negDef (v : HeightOneSpectrum (𝓞 K)) :
    FaltingsHodgeNegDef (faltingsModuliPairing N X)
      (fun c : {c : (F v).components // c.1 ∉ faltingsHodgeDrop X F v} =>
        finitePrime (RR.Prime X.C₀) (InfinitePlace K) c.1.1) := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  have hform : ∀ u : (F v).components → ℝ,
      componentIntersection (faltingsHodgeFibreMatrix SA (F v)) u u =
        ∑ i, ∑ j, u i * u j * (faltingsModuliPairing N X).pair
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) i.1)
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) j.1) := by
    intro u
    unfold componentIntersection faltingsHodgeFibreMatrix
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change u i * SA.pair _ _ * u j = u i * u j * SA.pair _ _
      ring
  have hconn := faltingsHodgeFibreConnected_of_geometricallyIrreducible (F v) X.geomIrred
  refine faltingsHodge_negDef_subtype
    (e := fun c : (F v).components => finitePrime (RR.Prime X.C₀) (InfinitePlace K) c.1)
    (p := fun c => c.1 ∉ faltingsHodgeDrop X F v) (a := (F v).mult) ?_ ?_ ?_
  · intro u
    rw [← hform]
    exact faltingsHodge_fibre_negSemidef SA (F v) u
  · intro u hu
    rw [← hform] at hu
    exact (faltingsHodge_fibre_square_zero_iff SA (F v) hconn u).mp hu
  · rintro u hu ⟨c, hc⟩
    funext i
    have hne : (F v).components.Nonempty := ⟨i.1, i.2⟩
    have hmem : hne.choose ∈ faltingsHodgeDrop X F v := by
      unfold faltingsHodgeDrop; rw [dif_pos hne]; exact Finset.mem_singleton_self _
    have h0 := hu ⟨hne.choose, hne.choose_spec⟩ (by simpa using hmem)
    rw [hc] at h0
    have hc0 : c = 0 :=
      (mul_eq_zero.mp h0).resolve_right ((F v).mult_pos ⟨hne.choose, hne.choose_spec⟩).ne'
    rw [hc, hc0, zero_mul]
    rfl

/-- The vertical family over S is negative definite (fibres over distinct places are
orthogonal: 4(b)). -/
theorem faltingsHodge_comp_negDef (S : Finset (HeightOneSpectrum (𝓞 K))) :
    FaltingsHodgeNegDef (faltingsModuliPairing N X) (faltingsHodgeComp X F S) := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  refine faltingsHodge_negDef_sigma
    (e := fun (v : S) (c : {c : (F v.1).components // c.1 ∉ faltingsHodgeDrop X F v.1}) =>
      finitePrime (RR.Prime X.C₀) (InfinitePlace K) c.1.1)
    (fun v => faltingsHodge_fibre_negDef N X F v.1) ?_
  intro a b hab i j
  apply faltingsHodge_pair_vertical_distinct_places SA _ _ ((F a.1).vertical i.1)
    ((F b.1).vertical j.1)
  rw [((F a.1).mem_components _).mp i.1.2, ((F b.1).mem_components _).mp j.1.2]
  intro h
  exact hab (Subtype.ext (HeightOneSpectrum.ext h))

/-! ### Classes in Pic⁰(X_K) -/

theorem faltingsHodgeCls_eq (D : RR.Divisor X.C₀) (hD : faltingsHodgeDeg X D = 0) :
    faltingsHodgeCls N X D = QuotientAddGroup.mk ⟨D, hD⟩ := by
  unfold faltingsHodgeCls; rw [dif_pos hD]

theorem faltingsHodgeCls_add (D E : RR.Divisor X.C₀) (hD : faltingsHodgeDeg X D = 0)
    (hE : faltingsHodgeDeg X E = 0) :
    faltingsHodgeCls N X (D + E) = faltingsHodgeCls N X D + faltingsHodgeCls N X E := by
  have hDE : faltingsHodgeDeg X (D + E) = 0 := by rw [faltingsHodgeDeg_add, hD, hE, add_zero]
  rw [faltingsHodgeCls_eq N X _ hDE, faltingsHodgeCls_eq N X _ hD, faltingsHodgeCls_eq N X _ hE,
    ← QuotientAddGroup.mk_add]
  rfl

theorem faltingsHodgeCls_zsmul (D : RR.Divisor X.C₀) (hD : faltingsHodgeDeg X D = 0) (n : ℤ) :
    faltingsHodgeCls N X (n • D) = n • faltingsHodgeCls N X D := by
  have hnD : faltingsHodgeDeg X (n • D) = 0 := by rw [faltingsHodgeDeg_zsmul, hD, mul_zero]
  rw [faltingsHodgeCls_eq N X _ hnD, faltingsHodgeCls_eq N X _ hD, ← QuotientAddGroup.mk_zsmul]
  rfl

theorem faltingsHodgeCls_eq_zero_iff (D : RR.Divisor X.C₀) (hD : faltingsHodgeDeg X D = 0) :
    faltingsHodgeCls N X D = 0 ↔ D ∈ faltingsHodgeTrivialClasses N X := by
  rw [faltingsHodgeCls_eq N X _ hD, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

theorem faltingsHodgeCls_surjective (P : FaltingsHodgePic0 N X) :
    ∃ D : RR.Divisor X.C₀, ∃ hD : faltingsHodgeDeg X D = 0, faltingsHodgeCls N X D = P := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := QuotientAddGroup.mk_surjective P
  exact ⟨D, hD, faltingsHodgeCls_eq N X D hD⟩

theorem faltingsHodge_vertical_mem_trivial {T : Finset (HeightOneSpectrum (𝓞 K))}
    (z : FaltingsHodgeVerticalIndex T F → ℤ) :
    ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 ∈
      faltingsHodgeTrivialClasses N X := by
  refine AddSubgroup.sum_mem _ fun x _ => AddSubgroup.zsmul_mem _ ?_ _
  apply AddSubgroup.subset_closure
  refine Or.inl (Or.inr ?_)
  exact AddSubgroup.subset_closure ⟨x.2.1, (F x.1.1).vertical x.2, rfl⟩

theorem faltingsHodgePerp_add (D E : RR.Divisor X.C₀) (hD : FaltingsHodgePerp N X D)
    (hE : FaltingsHodgePerp N X E) : FaltingsHodgePerp N X (D + E) := fun p hp => by
  rw [(faltingsModuliPairing N X).add_right, hD p hp, hE p hp, add_zero]

/-! ### The Jacobian part -/

/-- Divisors D'_1, …, D'_r ⟂ V, of degree 0, whose classes are ℤ-independent in Pic⁰(X_K)
(r = rank): lift a maximal independent family and apply the vertical split. -/
theorem faltingsHodge_exists_jacobian_family (hsplit : FaltingsHodgeVerticalSplit N X F) :
    ∃ D' : Fin (Module.finrank ℤ (FaltingsHodgePic0 N X)) → RR.Divisor X.C₀,
      (∀ i, FaltingsHodgePerp N X (D' i)) ∧ (∀ i, faltingsHodgeDeg X (D' i) = 0) ∧
      LinearIndependent ℤ (fun i => faltingsHodgeCls N X (D' i)) := by
  obtain ⟨P, hP⟩ := exists_linearIndependent_of_le_finrank
    (R := ℤ) (M := FaltingsHodgePic0 N X) le_rfl
  choose D hD hDP using fun i => faltingsHodgeCls_surjective N X (P i)
  choose m hm T z hz using fun i => hsplit (D i) (hD i)
  refine ⟨fun i => m i • D i - ∑ x, z i x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1,
    hz, fun i => ?_, ?_⟩
  · rw [faltingsHodgeDeg_sub, faltingsHodgeDeg_nsmul, hD i, faltingsHodgeDeg_vertical_sum]
    ring
  · have hcls : ∀ i, faltingsHodgeCls N X (m i • D i - ∑ x, z i x •
        finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1) = (m i : ℤ) • P i := by
      intro i
      have hv := faltingsHodge_vertical_mem_trivial N X F (z i)
      have hvdeg := faltingsHodgeDeg_vertical_sum X (z i)
      have hsub : m i • D i - ∑ x, z i x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 =
          ((m i : ℤ) • D i) + (-1 : ℤ) • ∑ x, z i x •
            finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 := by
        rw [natCast_zsmul, neg_one_zsmul, sub_eq_add_neg]
      rw [hsub, faltingsHodgeCls_add N X _ _ (by rw [faltingsHodgeDeg_zsmul, hD i, mul_zero])
        (by rw [faltingsHodgeDeg_zsmul, hvdeg, mul_zero]),
        faltingsHodgeCls_zsmul N X _ (hD i), faltingsHodgeCls_zsmul N X _ hvdeg,
        (faltingsHodgeCls_eq_zero_iff N X _ hvdeg).mpr hv, hDP i, smul_zero, add_zero]
    simp_rw [hcls]
    rw [Fintype.linearIndependent_iff] at hP ⊢
    intro c hc i
    have := hP (fun i => c i * m i) (by simpa [mul_smul] using hc) i
    exact (mul_eq_zero.mp this).resolve_right (by exact_mod_cast (hm i).ne')

/-- Theorem 4(c) and the positive definiteness of ĥ: the Jacobian family is negative
definite, its Gram matrix being −2[K:ℚ]·⟨P'_i, P'_j⟩. -/
theorem faltingsHodge_jacobian_negDef (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T) {r : ℕ}
    (D' : Fin r → RR.Divisor X.C₀) (hperp : ∀ i, FaltingsHodgePerp N X (D' i))
    (hdeg : ∀ i, faltingsHodgeDeg X (D' i) = 0)
    (hli : LinearIndependent ℤ (fun i => faltingsHodgeCls N X (D' i))) :
    FaltingsHodgeNegDef (faltingsModuliPairing N X) D' := by
  set I := faltingsModuliPairing N X
  set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdK_def
  have hdK : 0 < dK := by rw [hdK_def]; exact_mod_cast Module.finrank_pos
  have hgram : ∀ i j, I.pair (D' i) (D' j) = -2 * dK *
      T.neronTatePairing (faltingsHodgeCls N X (D' i)) (faltingsHodgeCls N X (D' j)) := by
    intro i j
    have hij := faltingsHodge_theorem4c N X T h05 h06 h07 (D' i + D' j)
      (faltingsHodgePerp_add N X _ _ (hperp i) (hperp j))
      (by rw [faltingsHodgeDeg_add, hdeg i, hdeg j, add_zero])
    have hi := faltingsHodge_theorem4c N X T h05 h06 h07 (D' i) (hperp i) (hdeg i)
    have hj := faltingsHodge_theorem4c N X T h05 h06 h07 (D' j) (hperp j) (hdeg j)
    rw [faltingsHodgeCls_add N X _ _ (hdeg i) (hdeg j)] at hij
    rw [I.add_left, I.add_right, I.add_right, I.symm (D' j) (D' i), hi, hj] at hij
    unfold FaltingsHodgeThetaData.neronTatePairing
    linarith
  have htors : ∀ z : Fin r → ℤ,
      IsOfFinAddOrder (∑ i, z i • faltingsHodgeCls N X (D' i)) → z = 0 := by
    intro z hz
    obtain ⟨n, hn, hn0⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).mp hz
    rw [Fintype.linearIndependent_iff] at hli
    funext i
    have := hli (fun i => (n : ℤ) * z i) (by
      rw [Finset.smul_sum] at hn0
      simpa [mul_smul, natCast_zsmul] using hn0) i
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hn.ne')
  intro t ht
  have hpos := h07.posDef r (fun i => faltingsHodgeCls N X (D' i)) htors t ht
  simp_rw [hgram]
  have : ∑ i, ∑ j, t i * t j * (-2 * dK * T.neronTatePairing (faltingsHodgeCls N X (D' i))
      (faltingsHodgeCls N X (D' j))) = -2 * dK * ∑ i, ∑ j, t i * t j *
        T.neronTatePairing (faltingsHodgeCls N X (D' i)) (faltingsHodgeCls N X (D' j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  nlinarith

/-- The count m = Σ_{v ∈ S} (#components(F_v) − 1) + rank Jac(X_K)(K) + 1. -/
def faltingsHodgeMinusCount (S : Finset (HeightOneSpectrum (𝓞 K))) : ℕ :=
  ∑ v ∈ S, ((F v).components.card - 1) + Module.finrank ℤ (FaltingsHodgePic0 N X) + 1

/-- **H09, minus signs, lower bound**: m divisors with negative definite Gram form. -/
theorem faltingsHodge_theorem4d_minus_lower (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hsplit : FaltingsHodgeVerticalSplit N X F)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ e : Fin (faltingsHodgeMinusCount N X F S) → RR.Divisor X.C₀,
      FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨D', hperp, hdeg, hli⟩ := faltingsHodge_exists_jacobian_family N X F hsplit
  have horth : ∀ x i, (faltingsModuliPairing N X).pair (faltingsHodgeComp X F S x) (D' i) = 0 :=
    fun x i => hperp i x.2.1.1 ((F x.1.1).vertical x.2.1)
  have hc := faltingsHodge_negDef_sum (I := faltingsModuliPairing N X) (faltingsHodgeComp X F S) D'
    (faltingsHodge_comp_negDef N X F S) (faltingsHodge_jacobian_negDef N X T h05 h06 h07 D' hperp
      hdeg hli) horth
  let w : InfinitePlace K := Classical.arbitrary _
  have hw : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hK := faltingsHodge_canonical_degree N X hgen
  obtain ⟨t, ht⟩ := faltingsHodge_negDef_extend (I := faltingsModuliPairing N X) _ hc
    (frrCanonicalOmegaRel X.C X.regular X.dim)
    (fun t => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w t) ((w.mult : ℝ) * (2 * g - 2))
    (by nlinarith)
    (fun t x => by
      cases x with
      | inl x =>
        exact faltingsHodge_pair_vertical_infiniteFibre
          (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
            X.connected) _ ((F x.1.1).vertical x.2.1) w t
      | inr i =>
        change (faltingsModuliPairing N X).pair (D' i) _ = 0
        rw [faltingsHodge_fibre_pair, hdeg i, mul_zero])
    (fun t => by rw [faltingsHodge_fibre_pair, hK]; ring)
    (fun s t => ArakelovPairingSpec.actual_fibre_fibre X.C₀ X.regular X.dim X.smooth (N.P K X)
      (N.A K X) X.connected w w s t)
  have hcard : Fintype.card ((FaltingsHodgeCompIndex X F S ⊕
      Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕ Unit) =
      faltingsHodgeMinusCount N X F S := by
    rw [Fintype.card_sum, Fintype.card_sum, faltingsHodgeCompIndex_card, Fintype.card_fin,
      Fintype.card_unit]
    rfl
  exact ⟨_, faltingsHodge_negDef_equiv (Fintype.equivFinOfCardEq hcard).symm _ ht⟩

/-! ### The upper bound: every divisor is numerically in the span -/

theorem faltingsHodgeCls_sum {ι : Type*} [Fintype ι] (D : ι → RR.Divisor X.C₀) (z : ι → ℤ)
    (hD : ∀ i, faltingsHodgeDeg X (D i) = 0) :
    faltingsHodgeCls N X (∑ i, z i • D i) = ∑ i, z i • faltingsHodgeCls N X (D i) := by
  have hdeg : faltingsHodgeDeg X (∑ i, z i • D i) = 0 := by
    have h := map_sum (faltingsHodgeDegHom X) (fun i => z i • D i) Finset.univ
    change faltingsHodgeDeg X _ = ∑ i, faltingsHodgeDeg X _ at h
    rw [h]
    exact Finset.sum_eq_zero fun i _ => by rw [faltingsHodgeDeg_zsmul, hD i, mul_zero]
  have hk : (⟨∑ i, z i • D i, hdeg⟩ : (faltingsHodgeDegHom X).ker) =
      ∑ i, z i • (⟨D i, hD i⟩ : (faltingsHodgeDegHom X).ker) := by
    apply Subtype.ext
    simp
  rw [faltingsHodgeCls_eq N X _ hdeg, hk]
  change QuotientAddGroup.mk' _ _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul, faltingsHodgeCls_eq N X _ (hD i)]; rfl

theorem faltingsHodge_fibre_eq_sum (v : HeightOneSpectrum (𝓞 K)) :
    (F v).fibre = ∑ c ∈ (F v).components,
      ((F v).multiplicity c : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) c := by
  refine Prod.ext ?_ ?_
  · simp [faltingsHodgeFibreDivisor, finitePrime, includeFinite, Prod.fst_sum]
  · simp [faltingsHodgeFibreDivisor, finitePrime, includeFinite, Prod.snd_sum]

/-- **H09, minus signs, upper bound**: no m + 1 divisors have a negative definite Gram form. -/
theorem faltingsHodge_theorem4d_minus_upper (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (hsplit : FaltingsHodgeVerticalSplit N X F)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (h12 : FaltingsHodgeMordellWeil N X)
    (hfd : ∀ v : HeightOneSpectrum (𝓞 K), ∃ c : ℝ, ∀ y : RR.Divisor X.C₀,
      (faltingsModuliPairing N X).pair (F v).fibre y = c * faltingsHodgeDeg X y)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
      (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) :
    ∀ e : Fin (faltingsHodgeMinusCount N X F S + 1) → RR.Divisor X.C₀,
      ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e := by
  obtain ⟨D', hperp, hdeg, hli⟩ := faltingsHodge_exists_jacobian_family N X F hsplit
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  let w : InfinitePlace K := Classical.arbitrary _
  have hw : (w.mult : ℝ) ≠ 0 := by exact_mod_cast w.mult_pos.ne'
  let b : (FaltingsHodgeCompIndex X F S ⊕ Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕
      Fin 2 → RR.Divisor X.C₀ :=
    Sum.elim (Sum.elim (faltingsHodgeComp X F S) D')
      ![frrCanonicalOmegaRel X.C X.regular X.dim, infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1]
  have hF1 : infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1 ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    faltingsHodgeNumSpan_base b (Sum.inr 1)
  have hKc : frrCanonicalOmegaRel X.C X.regular X.dim ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    faltingsHodgeNumSpan_base b (Sum.inr 0)
  have hD'W : ∀ i, D' i ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun i =>
    faltingsHodgeNumSpan_base b (Sum.inl (Sum.inr i))
  have hF1y : ∀ y, (faltingsModuliPairing N X).pair
      (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) y = w.mult * faltingsHodgeDeg X y := by
    intro y
    rw [(faltingsModuliPairing N X).symm, faltingsHodge_fibre_pair, one_mul]
  -- numerically proportional to F_w
  have hprop : ∀ (x : RR.Divisor X.C₀) (c : ℝ),
      (∀ y, (faltingsModuliPairing N X).pair x y = c * faltingsHodgeDeg X y) →
      x ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x c hx
    refine faltingsHodgeNumSpan_of_num b
      (fun _ : Unit => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) (fun _ => hF1)
      (fun _ => c / w.mult) x fun y => ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, hF1y, hx]
    field_simp
  have hinf : ∀ r, includeInfinite (RR.Prime X.C₀) (InfinitePlace K) r ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro r
    refine hprop _ (archFibreMass r) fun y => ?_
    rw [(faltingsModuliPairing N X).symm]
    have h := ArakelovPairingSpec.pair_includeInfinite SA y r
    change (faltingsModuliPairing N X).pair _ _ = faltingsHodgeDeg X y * _ at h
    rw [h, mul_comm]
  have hfib : ∀ v, (F v).fibre ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    fun v => (hfd v).elim fun c hc => hprop _ c hc
  have hprime : ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal ≠ ⊥ →
      finitePrime (RR.Prime X.C₀) (InfinitePlace K) p ∈
        faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro p hp
    let v : HeightOneSpectrum (𝓞 K) := ⟨(X.C₀.f p.1).asIdeal, (X.C₀.f p.1).isPrime, hp⟩
    have hpc : p ∈ (F v).components := ((F v).mem_components p).mpr rfl
    by_cases hvS : v ∈ S ∧ p ∉ faltingsHodgeDrop X F v
    · exact faltingsHodgeNumSpan_base b (Sum.inl (Sum.inl ⟨⟨v, hvS.1⟩, ⟨⟨p, hpc⟩, hvS.2⟩⟩))
    · have hrest : ∀ c ∈ (F v).components.erase p,
          finitePrime (RR.Prime X.C₀) (InfinitePlace K) c ∈
            faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
        intro c hc
        obtain ⟨hcp, hcc⟩ := Finset.mem_erase.mp hc
        by_cases hv : v ∈ S
        · have hpd : p ∈ faltingsHodgeDrop X F v := by
            by_contra h; exact hvS ⟨hv, h⟩
          have hcd : c ∉ faltingsHodgeDrop X F v := by
            intro hcd
            unfold faltingsHodgeDrop at hpd hcd
            split_ifs at hpd hcd
            · exact hcp ((Finset.mem_singleton.mp hcd).trans (Finset.mem_singleton.mp hpd).symm)
            · simp at hpd
          exact faltingsHodgeNumSpan_base b (Sum.inl (Sum.inl ⟨⟨v, hv⟩, ⟨⟨c, hcc⟩, hcd⟩⟩))
        · exact absurd (hS v hv c p (((F v).mem_components c).mp hcc) rfl) hcp
      have hsplitF : ((F v).multiplicity p : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) p =
          (F v).fibre - ∑ c ∈ (F v).components.erase p,
            ((F v).multiplicity c : ℤ) • finitePrime (RR.Prime X.C₀) (InfinitePlace K) c := by
        rw [faltingsHodge_fibre_eq_sum X F v, ← Finset.add_sum_erase _ _ hpc]
        abel
      refine faltingsHodgeNumSpan_of_zsmul b _ ((F v).multiplicity p : ℤ)
        (by exact_mod_cast ((F v).multiplicity_pos p hpc).ne') ?_
      rw [hsplitF]
      exact AddSubgroup.sub_mem _ (hfib v) (AddSubgroup.sum_mem _ fun c hc =>
        AddSubgroup.zsmul_mem _ (hrest c hc) _)
  have hprinc : ∀ f, RR.arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f ∈
      faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun f =>
    ⟨0, fun y => by
      rw [show (faltingsModuliPairing N X).pair _ y = 0 from
        RR.arakelovPrincipal_pair_eq_zero SA f (hM5b f) y]
      simp⟩
  have htriv : faltingsHodgeTrivialClasses N X ≤ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
    by
    unfold faltingsHodgeTrivialClasses
    rw [AddSubgroup.closure_le]
    rintro x ((⟨f, rfl⟩ | hx) | ⟨r, rfl⟩)
    · exact hprinc f
    · refine (AddSubgroup.closure_le _).mpr ?_ hx
      rintro _ ⟨p, hp, rfl⟩
      exact hprime p hp
    · exact hinf r
  have hvsum : ∀ (T' : Finset (HeightOneSpectrum (𝓞 K))) (z : FaltingsHodgeVerticalIndex T' F → ℤ),
      ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1 ∈
        faltingsHodgeNumSpan (faltingsModuliPairing N X) b := fun T' z =>
    AddSubgroup.sum_mem _ fun x _ => AddSubgroup.zsmul_mem _ (hprime _ ((F x.1.1).vertical x.2)) _
  -- the Jacobian part (H11, H12)
  have hJ : ∀ x' : RR.Divisor X.C₀, faltingsHodgeDeg X x' = 0 →
      x' ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x' hx'
    have hnot : ¬ LinearIndependent ℤ (Fin.cons (faltingsHodgeCls N X x')
        (fun i => faltingsHodgeCls N X (D' i)) :
          Fin (Module.finrank ℤ (FaltingsHodgePic0 N X) + 1) → FaltingsHodgePic0 N X) := by
      intro hli'
      have hc := hli'.cardinal_le_rank
      rw [Cardinal.mk_fin, ← Cardinal.cast_toNat_of_lt_aleph0 h12.2] at hc
      have : Module.finrank ℤ (FaltingsHodgePic0 N X) + 1 ≤
          Cardinal.toNat (Module.rank ℤ (FaltingsHodgePic0 N X)) := by exact_mod_cast hc
      have h' : Cardinal.toNat (Module.rank ℤ (FaltingsHodgePic0 N X)) =
          Module.finrank ℤ (FaltingsHodgePic0 N X) := rfl
      omega
    rw [Fintype.linearIndependent_iff] at hnot
    push_neg at hnot
    obtain ⟨gg, hgg, i0, hi0⟩ := hnot
    rw [Fin.sum_univ_succ] at hgg
    simp only [Fin.cons_zero, Fin.cons_succ] at hgg
    have hn : gg 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hgg
      rw [Fintype.linearIndependent_iff] at hli
      have := hli (fun i => gg i.succ) hgg
      apply hi0
      cases i0 using Fin.cases with
      | zero => exact h0
      | succ i => exact this i
    have hdsum := faltingsHodgeCls_sum N X D' (fun i => gg i.succ) hdeg
    have hx'' : gg 0 • x' + ∑ i, gg i.succ • D' i ∈ faltingsHodgeTrivialClasses N X := by
      have hd1 : faltingsHodgeDeg X (gg 0 • x') = 0 := by
        rw [faltingsHodgeDeg_zsmul, hx', mul_zero]
      have hd2 : faltingsHodgeDeg X (∑ i, gg i.succ • D' i) = 0 := by
        have h := map_sum (faltingsHodgeDegHom X) (fun i => gg i.succ • D' i) Finset.univ
        change faltingsHodgeDeg X _ = ∑ i, faltingsHodgeDeg X _ at h
        rw [h]
        exact Finset.sum_eq_zero fun i _ => by rw [faltingsHodgeDeg_zsmul, hdeg i, mul_zero]
      rw [← faltingsHodgeCls_eq_zero_iff N X _ (by rw [faltingsHodgeDeg_add, hd1, hd2, add_zero]),
        faltingsHodgeCls_add N X _ _ hd1 hd2, faltingsHodgeCls_zsmul N X _ hx', hdsum]
      exact hgg
    have hmem := htriv hx''
    have hsum : ∑ i, gg i.succ • D' i ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b :=
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hD'W i) _
    refine faltingsHodgeNumSpan_of_zsmul b x' (gg 0) hn ?_
    have := AddSubgroup.sub_mem _ hmem hsum
    rwa [add_sub_cancel_right] at this
  -- every divisor
  have hall : ∀ x, x ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
    intro x
    obtain ⟨d, hd⟩ := faltingsHodgeDeg_int X x
    obtain ⟨δ, hδ⟩ := faltingsHodgeDeg_int X (frrCanonicalOmegaRel X.C X.regular X.dim)
    have hKdeg := faltingsHodge_canonical_degree N X hgen
    have hδ0 : δ ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hδ
      have : (2 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    set x0 := δ • x - d • frrCanonicalOmegaRel X.C X.regular X.dim with hx0
    have hdeg0 : faltingsHodgeDeg X x0 = 0 := by
      rw [hx0, faltingsHodgeDeg_sub, faltingsHodgeDeg_zsmul, faltingsHodgeDeg_zsmul, hd, hδ]
      ring
    obtain ⟨m, hm, T', z, hperp'⟩ := hsplit x0 hdeg0
    have hx' := hJ (m • x0 - ∑ x, z x • finitePrime (RR.Prime X.C₀) (InfinitePlace K) x.2.1)
      (by rw [faltingsHodgeDeg_sub, faltingsHodgeDeg_nsmul, hdeg0, faltingsHodgeDeg_vertical_sum]
          ring)
    have hmx0 : (m : ℤ) • x0 ∈ faltingsHodgeNumSpan (faltingsModuliPairing N X) b := by
      have := AddSubgroup.add_mem _ hx' (hvsum T' z)
      rwa [sub_add_cancel, ← natCast_zsmul] at this
    have hx0W := faltingsHodgeNumSpan_of_zsmul b x0 m (by exact_mod_cast hm.ne') hmx0
    refine faltingsHodgeNumSpan_of_zsmul b x δ hδ0 ?_
    have := AddSubgroup.add_mem _ hx0W (AddSubgroup.zsmul_mem _ hKc d)
    rwa [hx0, sub_add_cancel] at this
  -- one plus sign gives a positive vector
  have hidx := faltingsHodge_index_nonpos N X F hsplit T h05 h06 h07
  obtain ⟨h, hh⟩ := (faltingsHodge_theorem4d_one_plus N X hidx hg hgen).1
  intro e he
  have hcard : Fintype.card ((FaltingsHodgeCompIndex X F S ⊕
      Fin (Module.finrank ℤ (FaltingsHodgePic0 N X))) ⊕ Fin 2) =
      faltingsHodgeMinusCount N X F S + 1 := by
    rw [Fintype.card_sum, Fintype.card_sum, faltingsHodgeCompIndex_card, Fintype.card_fin,
      Fintype.card_fin]
    rfl
  exact faltingsHodge_no_negDef_of_numSpan b hall h hh _
    (faltingsHodge_negDef_equiv (Fintype.equivFinOfCardEq hcard) e he)

/-- **H09 — Faltings 1984, Theorem 4(d).** The intersection form has one plus sign, and the
maximal dimension of a negative definite family is
m = Σ_{v ∈ S} (#components(F_v) − 1) + rank Jac(X_K)(K) + 1, for the actual fibres F_v and any
finite set S of places containing every reducible fibre. The fibre degree (conservation of
number) is proved, and the vertical split follows from it and `hS`. -/
theorem faltingsHodge_theorem4d (hg : 2 ≤ g) (hgen : FaltingsModuliHasGenus N X g)
    (T : FaltingsHodgeThetaData N X) (h05 : FaltingsHodgeH05 T)
    (h06 : FaltingsHodgeThetaIsometry T) (h07 : FaltingsHodgeNeronTate T)
    (h12 : FaltingsHodgeMordellWeil N X)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f)
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : ∀ v ∉ S, ∀ p q : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = v.asIdeal →
      (X.C₀.f q.1).asIdeal = v.asIdeal → p = q) :
    ((∃ h : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair h h) ∧
      ∀ x y : RR.Divisor X.C₀, 0 < (faltingsModuliPairing N X).pair x x →
        (faltingsModuliPairing N X).pair x x * (faltingsModuliPairing N X).pair y y ≤
          (faltingsModuliPairing N X).pair x y ^ 2) ∧
    (∃ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S) → RR.Divisor X.C₀,
      FaltingsHodgeNegDef (faltingsModuliPairing N X) e) ∧
    ∀ e : Fin (faltingsHodgeMinusCount N X (faltingsHodgeActualFibre X) S + 1) → RR.Divisor X.C₀,
      ¬ FaltingsHodgeNegDef (faltingsModuliPairing N X) e :=
  have hfd := faltingsHodgeFibreDegreeActual_holds N X
  have hsplit : FaltingsHodgeVerticalSplit N X (faltingsHodgeActualFibre X) :=
    faltingsHodgeVerticalSplit_of_fibreDegree N X _ hfd ⟨S, hS⟩
  ⟨faltingsHodge_theorem4d_one_plus N X
      (faltingsHodge_index_nonpos N X _ hsplit T h05 h06 h07) hg hgen,
    faltingsHodge_theorem4d_minus_lower N X _ hg hgen hsplit T h05 h06 h07 S,
    faltingsHodge_theorem4d_minus_upper N X _ hg hgen hsplit T h05 h06 h07 h12
      (fun v => ⟨_, hfd v⟩) hM5b S hS⟩

end ArithCoh.Faltings.HodgeIndex
