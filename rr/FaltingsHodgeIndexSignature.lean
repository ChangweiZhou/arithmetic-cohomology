import FaltingsHodgeIndex
import FaltingsHodgeIndexSignatureCore
import FaltingsHodgeFibreConnectedDischarge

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

Inputs (all from `FaltingsHodgeIndexInput` or existing named Props): the A01 fibres `F`, the
vertical split, H05, H06, H07, H12, `FaltingsHodgeFibreDegree`, the irreducibility of the fibres
outside S, M5b (`ArakelovPrincipalHorizontalBalance`), the genus g ≥ 2.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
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
      (mul_eq_zero.mp h0).resolve_right (F v).mult_pos ⟨hne.choose, hne.choose_spec⟩ |>.ne'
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

end ArithCoh.Faltings.HodgeIndex
