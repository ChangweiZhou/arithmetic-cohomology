import RequestProject.Deligne.Noether.FibreResidue
import RequestProject.Deligne.Noether.FibreChain
import RequestProject.Deligne.Noether.NodeMeetLength

/-! # Chain form of fibre connectedness (consumer shape `FaltingsHodgeFibreConnected`)

* `CodimOnePoint C`: points with `dim 𝒪_{X,x} = 1` (verbatim the consumer's `actualRRPrime C`).
* `meetTerm C chart p q x = ℓ(𝒪_x/(I_p + I_q)).toNat · log #κ(x)`, the summand of the consumer's
  `actualRRDistinctPrimeFiniteIntersection` (with `I = closureIdealAt` on the chosen chart).
* **`meetTerm_pos`**: at a meeting point of distinct codimension-one `p, q` over a nonzero prime
  the term is `> 0` (N13ML length `≥ 1`; `#κ(x) ≥ 2`, `FibreResidue`).
* **`fibre_chain_of_geometricallyIrreducible`**: `C.X` integral, stalk dims `≤ 2`, generic
  fibre geometrically irreducible ⇒ any two codimension-one points over `v` are joined by a
  chain of distinct ones with positive finite intersection (`curve_fibre_isConnected`, the cover
  `exists_codimOne_specializes`, `chain_of_isPreconnected`).
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom
open scoped BigOperators

namespace ArithCoh.Deligne.Noether

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- The codimension-one points of `C.X` (verbatim the consumer's `actualRRPrime C`). -/
abbrev CodimOnePoint : Type := {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

/-- The local term `ℓ(𝒪_x / (I_p + I_q)) · log #κ(x)` of the consumer's finite intersection. -/
def meetTerm (chart : ∀ x : C.X, {U : C.X.affineOpens // x ∈ U.1}) (p q x : C.X) : ℝ :=
  ((Module.length (C.X.presheaf.stalk x) ((C.X.presheaf.stalk x) ⧸
      (closureIdealAt (chart x).1 x (chart x).2 p ⊔ closureIdealAt (chart x).1 x (chart x).2 q))).toNat
    : ℝ) * Real.log (Nat.card (C.X.presheaf.stalk x ⧸
      IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) : ℝ)

theorem meetTerm_nonneg (chart : ∀ x : C.X, {U : C.X.affineOpens // x ∈ U.1}) (p q x : C.X) :
    0 ≤ meetTerm C chart p q x :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-- **A meeting point contributes positively.** `C.X` integral with stalk dimensions `≤ 2`,
`p ≠ q` codimension one, `x ∈ closure {p} ∩ closure {q}` over a nonzero prime. -/
theorem meetTerm_pos [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (chart : ∀ x : C.X, {U : C.X.affineOpens // x ∈ U.1}) (p q : CodimOnePoint C) (hpq : p ≠ q)
    (x : C.X) (hpx : p.1 ⤳ x) (hqx : q.1 ⤳ x) (hxv : (C.f x).asIdeal ≠ ⊥) :
    0 < meetTerm C chart p.1 q.1 x := by
  haveI := curve_isLocallyNoetherian C
  have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  obtain ⟨hPp, hPh⟩ := closureIdealAt_prime_height (chart x).1 x (chart x).2 p.1 hpx p.2
  obtain ⟨hQp, hQh⟩ := closureIdealAt_prime_height (chart x).1 x (chart x).2 q.1 hqx q.2
  have hne := closureIdealAt_ne (chart x).1 x (chart x).2 p.1 q.1 hpx hqx hpq'
  have hl := (length_quot_sup_finite_pos (hdim x) _ _ hPh hQh hne).2
  obtain ⟨-, hcard⟩ := residue_finite_card_ge_two C hdim x p.1 q.1 hpx hqx hpq' p.2 q.2 hxv
  refine mul_pos (by exact_mod_cast hl) (Real.log_pos ?_)
  exact_mod_cast hcard

/-- A specialization of a point over a maximal ideal lies over the same ideal. -/
theorem f_eq_of_specializes {a y : C.X} (hay : a ⤳ y) (ha : (C.f a).asIdeal ≠ ⊥) :
    C.f y = C.f a := by
  have hle : (C.f a).asIdeal ≤ (C.f y).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr (hay.map C.f.continuous)
  exact (PrimeSpectrum.ext ((Ideal.IsPrime.isMaximal (C.f a).isPrime ha).eq_of_le
    (C.f y).isPrime.ne_top hle)).symm

/-- **Chain form of fibre connectedness** (the consumer's `FaltingsHodgeFibreConnected`, with
the meeting support and chart choice abstracted). `C.X` integral with stalk dimensions `≤ 2`,
generic fibre geometrically irreducible; `S` the codimension-one points over `v`; `supp p q`
any finite set equal to `closure {p} ∩ closure {q}`. Then any two members of `S` are joined by a
chain of distinct members with positive `∑_{x ∈ supp} ℓ(𝒪_x/(I_p+I_q)) · log #κ(x)`. -/
theorem fibre_chain_of_geometricallyIrreducible [IsIntegral C.X]
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    [GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (S : Finset (CodimOnePoint C))
    (hS : ∀ c : CodimOnePoint C, c ∈ S ↔ (C.f c.1).asIdeal = v.asIdeal)
    (supp : ∀ p q : CodimOnePoint C, p ≠ q → Finset C.X)
    (hsupp : ∀ p q h, (supp p q h : Set C.X) = closure {p.1} ∩ closure {q.1})
    (chart : ∀ x : C.X, {U : C.X.affineOpens // x ∈ U.1}) (i j : S) :
    Relation.ReflTransGen (fun a b : S => ∃ h : a.1 ≠ b.1,
      0 < ∑ x ∈ supp a.1 b.1 h, meetTerm C chart a.1.1 b.1.1 x) i j := by
  let 𝔭 : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  have hv : ∀ c : S, (C.f c.1.1).asIdeal ≠ ⊥ := fun c => by
    rw [(hS c.1).mp c.2]; exact v.ne_bot
  have hconn := curve_fibre_isConnected C 𝔭 v.ne_bot
  have hgen := exists_mem_generic_of_geometricallyIrreducible (K := K) C.f
  let Z : S → Set C.X := fun c => closure {c.1.1}
  have hsub : ∀ c : S, Z c ⊆ C.f ⁻¹' {𝔭} := by
    intro c y hy
    have h := f_eq_of_specializes C (specializes_iff_mem_closure.mpr hy) (hv c)
    simp only [Set.mem_preimage, Set.mem_singleton_iff, h]
    exact PrimeSpectrum.ext ((hS c.1).mp c.2)
  have hcov : C.f ⁻¹' {𝔭} ⊆ ⋃ c, Z c := by
    intro y hy
    have hyv : (C.f y).asIdeal = v.asIdeal := by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy; rw [hy]
    obtain ⟨c, hc1, hcy, hfc⟩ := exists_codimOne_specializes C hgen y
      (by rw [hyv]; exact v.ne_bot)
    have hcS : (⟨c, hc1⟩ : CodimOnePoint C) ∈ S := (hS _).mpr (by rw [hfc, hyv])
    exact Set.mem_iUnion.mpr ⟨⟨_, hcS⟩, specializes_iff_mem_closure.mp hcy⟩
  have hchain := chain_of_isPreconnected (C.f ⁻¹' {𝔭}) Z (fun _ => isClosed_closure) hsub
    (fun c => ⟨c.1.1, subset_closure rfl⟩) hcov hconn.isPreconnected i j
  refine Relation.ReflTransGen.mono ?_ hchain
  rintro a b ⟨hab, y, hya, hyb⟩
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  refine ⟨hab', ?_⟩
  have hysupp : y ∈ supp a.1 b.1 hab' := by
    rw [← Finset.mem_coe, hsupp]; exact ⟨hya, hyb⟩
  have hpos := meetTerm_pos C hdim chart a.1 b.1 hab' y (specializes_iff_mem_closure.mpr hya)
    (specializes_iff_mem_closure.mpr hyb)
    (by rw [f_eq_of_specializes C (specializes_iff_mem_closure.mpr hya) (hv a)]; exact hv a)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun x _ => meetTerm_nonneg C chart _ _ x)
    hysupp)

end ArithCoh.Deligne.Noether
