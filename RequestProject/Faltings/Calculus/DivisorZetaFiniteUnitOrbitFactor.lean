import RequestProject.Faltings.Calculus.DivisorZetaUnitOrbitSectionSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
import RequestProject.Faltings.Calculus.DivisorZetaFullLatticeUnitDivergence

/-!
# Faltings 1984 p.421: exact finite-unit orbit-volume factor

In a number field with a finite group of integral units (e.g. Q,
imaginary quadratic fields), the full-section Epstein sum and the
unit-orbit sum differ by the finite group order WHEN the unit action
on nonzero integral sections is free and the weight is invariant.

We prove this exact factor with a *constructed* equivalence
    (section unit orbits) × (integral units) ≃ nonzero sections,
then nonnegative infinite Fubini/Tonelli. No orbital counting
constant, quotient weight identity, or zeta pole is an input.

This is the correct arithmetic normalization of the earlier
rank-one Z07 model: over Q the order is 2, so the positive-section
sum has one half of the full nonzero Z-lattice Gaussian/zeta sum.

It is also the complementary case of the infinite-unit-rank
DIVERGENCE proved in DivisorZetaNumberFieldUnitDivergence.

The theorem does NOT say the original effective Cartier divisors
modulo (-2)-components are yet identified with these orbits.
That geometric bridge is handled separately by the concurrent
original-curve H0/Čech and cyclic-section work.
All Lean source is unverified WIP.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators ENNReal

open NumberField
namespace ArithCoh.Faltings.Calculus

/-- Free action implies EVERY orbit has precisely the group elements
as a set of representatives, by a constructed global bijection.

The target equivalence is genuine, not a cardinality hypothesis. -/
noncomputable def freeUnitAction_orbitTimesGroupEquiv
    {G X : Type*} [Group G] [MulAction G X]
    (hFree : ∀ x : X, Function.Injective (fun u : G => u • x)) :
    (MulAction.orbitRel.Quotient G X × G) ≃ X := by
  letI : Setoid X := MulAction.orbitRel G X
  let f : MulAction.orbitRel.Quotient G X × G → X :=
    fun p => p.2 • Quotient.out p.1
  have hRep (q : MulAction.orbitRel.Quotient G X) (u : G) :
      (Quotient.mk'' (u • Quotient.out q) :
        MulAction.orbitRel.Quotient G X) = q := by
    calc
      _ = (Quotient.mk'' (Quotient.out q) :
          MulAction.orbitRel.Quotient G X) := by
            apply Quotient.sound
            exact MulAction.mem_orbit _ u
      _ = q := Quotient.out_eq q
  have hinj : Function.Injective f := by
    rintro ⟨q,u⟩ ⟨q',v⟩ h
    have hq := congrArg
      (fun x : X => (Quotient.mk'' x :
        MulAction.orbitRel.Quotient G X)) h
    dsimp [f] at hq h
    rw [hRep q u, hRep q' v] at hq
    subst q'
    have huv : u = v := hFree (Quotient.out q) h
    simp [huv]
  have hsurj : Function.Surjective f := by
    intro x
    let q : MulAction.orbitRel.Quotient G X := Quotient.mk'' x
    have hx : (Quotient.out q) ∈ MulAction.orbit G x := by
      exact Quotient.mk_out x
    obtain ⟨u,hu⟩ := hx
    refine ⟨(q,u⁻¹), ?_⟩
    change u⁻¹ • Quotient.out q = x
    rw [←hu, inv_smul_smul]
  exact Equiv.ofBijective f ⟨hinj,hsurj⟩

/-- Nonnegative exact orbit-factor identity. Unlike a bound, this
preserves the leading pole coefficient (if it exists) exactly.
No convergence hypotheses are needed for ENNReal, and there
is no exchange-of-conditional-series mistake. -/
theorem finiteUnitAction_full_tsum_eq_card_mul_orbits
    {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    (hFree : ∀ x : X, Function.Injective (fun u : G => u • x))
    (w : X → ℝ≥0∞)
    (hInvariant : ∀ (u : G) (x : X), w (u • x) = w x) :
    (∑' x : X, w x) =
      (Fintype.card G : ℝ≥0∞) *
        (∑' q : MulAction.orbitRel.Quotient G X,
          w (Quotient.out q)) := by
  let e := freeUnitAction_orbitTimesGroupEquiv hFree
  calc
    (∑' x : X, w x) =
      ∑' p : MulAction.orbitRel.Quotient G X × G,
        w (e p) := by
          simpa using (e.tsum_eq w).symm
    _ = ∑' q : MulAction.orbitRel.Quotient G X,
        ∑' u : G, w (u • Quotient.out q) := by
          change (∑' p : MulAction.orbitRel.Quotient G X × G,
            w (p.2 • Quotient.out p.1)) = _
          exact ENNReal.tsum_prod
            (f := fun (q : MulAction.orbitRel.Quotient G X) (u : G) =>
              w (u • Quotient.out q))
    _ = ∑' q : MulAction.orbitRel.Quotient G X,
        ∑' _u : G, w (Quotient.out q) := by
          apply tsum_congr
          intro q
          apply tsum_congr
          intro u
          exact hInvariant u (Quotient.out q)
    _ = ∑' q : MulAction.orbitRel.Quotient G X,
        (Fintype.card G : ℝ≥0∞) * w (Quotient.out q) := by
          apply tsum_congr
          intro q
          simp [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [ENNReal.tsum_mul_left]

/-- The same exact finite-orbit factor on genuine nonzero
O_K-integral sections; no artificial group action or abstract orbit
cardinality factor is assumed. The hTorsionFree hypothesis is the
source's geometric fact from flatness of the original section sheaf,
not a disguised analytic residue or summability condition. -/
theorem numberField_finiteUnits_fullSectionSum_factor
    {K : Type*} [Field K] [NumberField K]
    [Fintype ((𝓞 K)ˣ)]
    {M : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    (hTorsionFree : ∀ (f : M), f ≠ 0 →
      ∀ a : (𝓞 K), a • f = 0 → a = 0)
    (weight : {f : M // f ≠ 0} → ℝ≥0∞)
    (hInvariant : ∀ (u : (𝓞 K)ˣ)
      (f : {f : M // f ≠ 0}), weight (u • f) = weight f) :
    (∑' f : {f : M // f ≠ 0}, weight f) =
      (Fintype.card ((𝓞 K)ˣ) : ℝ≥0∞) *
        (∑' q : arithmeticSectionUnitOrbits (K := K) (M := M),
          weight (arithmeticSectionOrbitRep q)) := by
  have hFree : ∀ f : {f : M // f ≠ 0},
      Function.Injective (fun u : (𝓞 K)ˣ => u • f) := by
    intro f u v h
    exact (torsionFree_unit_orbit_injective f.val f.property
      (hTorsionFree f.val f.property))
      (congrArg Subtype.val h)
  exact finiteUnitAction_full_tsum_eq_card_mul_orbits
    hFree weight hInvariant


end ArithCoh.Faltings.Calculus
