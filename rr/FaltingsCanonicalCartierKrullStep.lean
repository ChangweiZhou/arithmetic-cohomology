import FaltingsCanonicalCartierOrder
import FaltingsCanonicalCartierDivisorChart

/-! # Roadmap M2 (Lane K): the local Weil–Cartier step

`frrCanonical_krull_step`: on the regular integral surface, let `W ∋ x` carry frames of `O(-p)`
for every `p` in a finite set `S`, with local equations `τ_p ∈ K(X)ˣ`, and let `F ∈ K(X)ˣ` have
order `n_q` at every codimension-one generalization `q` of `x`, where `n` vanishes off `S`.
Then `F / ∏_{p∈S} τ_p^{n_p}` is a unit of `O_{X,x}`.

Proof: by Krull's criterion in the UFD `O_{X,x}` (`frrCanonical_ufd_unit_of_local`) it suffices
to check units at height-one primes `(π)`; each comes from a codimension-one point `q ⤳ x`
(`frrCanonical_heightOne_point`), where the order of the quotient is `n_q − n_q = 0`, because
`τ_q` is a uniformizer at `q` and `τ_p` (`p ≠ q`) is a unit there.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField IsLocalRing
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
open scoped Classical

namespace ArithCoh.Faltings.CanonicalCartier
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]

/-- The local equation of `p ∈ S` on `W` (and `1` off `S`). -/
def frrCanonicalLocalEq {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W)
    (p : RR.Prime C) : C.X.functionFieldˣ :=
  if hp : p ∈ S then
    Units.mk0 (frrCanonicalGermK C.X W hW (frrCanonicalIdealGen (RR.primeImmersion C p) (B p hp)))
      ((map_ne_zero_iff _ (frrCanonicalGermK_injective W hW)).mpr
        (frrCanonicalIdealGen_ne_zero _ (B p hp) hW))
  else 1

variable {C}
variable (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The order of a local equation at a codimension-one point of `W`. -/
theorem frrCanonicalOrdAt_localEq {W : C.X.Opens} (hW : genericPoint C.X ∈ W)
    (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W)
    (p : RR.Prime C) (hp : p ∈ S) (q : RR.Prime C) (hqW : q.1 ∈ W) :
    frrCanonicalOrdAt C hregular q.1 q.2 (frrCanonicalLocalEq C hW S B p) =
      if p = q then 1 else 0 := by
  have hval : (frrCanonicalLocalEq C hW S B p : C.X.functionField) =
      algebraMap (C.X.presheaf.stalk q.1) C.X.functionField
        (C.X.presheaf.germ W q.1 hqW (frrCanonicalIdealGen (RR.primeImmersion C p) (B p hp))) := by
    simp only [frrCanonicalLocalEq, dif_pos hp, Units.val_mk0]
    exact frrCanonicalGermK_eq_stalk hW hqW _
  split_ifs with hpq
  · subst hpq
    exact frrCanonicalOrdAt_irreducible p.2 _ _
      (frrCanonicalIdealGen_span_maximal _ (B p hp) hqW
        (fun T hT hpT => RR.primeImmersion_ker C p T hT hpT)) hval
  · haveI := RR.primeImmersion_isClosedImmersion C p
    have hnot : q.1 ∉ Set.range (RR.primeImmersion C p) := by
      rw [RR.primeImmersion_range, ← specializes_iff_mem_closure]
      intro hsp
      exact hpq (Subtype.ext (frrCanonical_codimOne_specializes_eq p.2 q.2 hsp))
    have hu := frrCanonicalIdealGen_isUnit_off (RR.primeImmersion C p) (B p hp) hqW hnot
    rw [frrCanonicalOrdAt_eq_zero_iff]
    exact ⟨hu.unit, by rw [hval, IsUnit.unit_spec]⟩

include hdim in
/-- **The local Weil–Cartier step.** -/
theorem frrCanonical_krull_step (x : C.X) {W : C.X.Opens} (hxW : x ∈ W)
    (hW : genericPoint C.X ∈ W) (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W)
    (n : RR.Prime C → ℤ) (hnS : ∀ p, p ∉ S → n p = 0) (F : C.X.functionFieldˣ)
    (hF : ∀ (y : C.X) (hy : ringKrullDim (C.X.presheaf.stalk y) = 1), y ⤳ x →
      frrCanonicalOrdAt C hregular y hy F = n ⟨y, hy⟩) :
    ∃ c : (C.X.presheaf.stalk x)ˣ,
      ((F * (∏ p ∈ S, frrCanonicalLocalEq C hW S B p ^ n p)⁻¹ : C.X.functionFieldˣ) :
        C.X.functionField) =
        algebraMap (C.X.presheaf.stalk x) C.X.functionField (c : C.X.presheaf.stalk x) := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI := frrCanonical_stalk_uniqueFactorization C hregular hdim x
  set w : C.X.functionFieldˣ := F * (∏ p ∈ S, frrCanonicalLocalEq C hW S B p ^ n p)⁻¹ with hw
  -- order zero at every codimension-one generalization
  have hord : ∀ (y : C.X) (hy : ringKrullDim (C.X.presheaf.stalk y) = 1), y ⤳ x →
      frrCanonicalOrdAt C hregular y hy w = 0 := by
    intro y hy hyx
    have hyW : y ∈ W := hyx.mem_open W.isOpen hxW
    rw [hw, frrCanonicalOrdAt_mul, frrCanonicalOrdAt_inv, frrCanonicalOrdAt_prod, hF y hy hyx]
    have hsum : ∑ p ∈ S, frrCanonicalOrdAt C hregular y hy
        (frrCanonicalLocalEq C hW S B p ^ n p) = n ⟨y, hy⟩ := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [frrCanonicalOrdAt_zpow,
          frrCanonicalOrdAt_localEq hregular hW S B p hp ⟨y, hy⟩ hyW])]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hq
      · rfl
      · exact (hnS _ hq).symm
    rw [hsum, add_neg_cancel]
  apply frrCanonical_ufd_unit_of_local (w : C.X.functionField) w.ne_zero
  intro π hπ
  haveI hQp : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  obtain ⟨y, hy1, hyx, hmem⟩ :=
    frrCanonical_heightOne_point (Ideal.span {π}) (frrCanonical_span_prime_height hπ)
  obtain ⟨u, hu⟩ := (frrCanonicalOrdAt_eq_zero_iff hy1 w).mp (hord y hy1 hyx)
  have hdvd : ∀ s : C.X.presheaf.stalk x, s ∉ Ideal.span {π} → ¬ π ∣ s :=
    fun s hs h => hs (Ideal.mem_span_singleton.mpr h)
  constructor
  · obtain ⟨r, s, hs, hrs⟩ := hmem w ⟨u, hu⟩
    exact ⟨r, s, hdvd s hs, hrs⟩
  · obtain ⟨r, s, hs, hrs⟩ := hmem (w : C.X.functionField)⁻¹
      ⟨((u⁻¹ : (C.X.presheaf.stalk y)ˣ) : C.X.presheaf.stalk y),
        by rw [hu, map_units_inv]⟩
    exact ⟨r, s, hdvd s hs, hrs⟩

end ArithCoh.Faltings.CanonicalCartier
