import ActualQFrobenioidMarking

/-!
# The genuine split q monoid in each actual fixed-prequotient function group

Source: IUT II Definition4.9(iii)-(iv), IUT III Remark3.9.4(iv).
The underlying functions are actual H-fixed field elements in the local
Galois Frobenioid, not postquotient invariants. Units are the kernel of the
native ord; the chosen root is the actual normalized N-th root of Q.

We construct precisely units + N_nat*root, its units-times-N_nat splitting,
and its pullbacks along ALL actual orbit-base arrows. The actual root
cocycle is a fixed PREQUOTIENT unit of prescribed N-torsion; it is retained
until the OWN-stage mu quotient. This is Galois transport, not a log shift.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualFixedStageQMonoid

open Iut.Frobenioid CategoryTheory
open ActualQMarkingDiagram ActualQFrobenioidMarking ActualGaloisMuFrobenioid

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
variable {N : ℕ} {Q : Kˣ}

/-- Actual fixed PREQUOTIENT local units. -/
abbrev stageUnits (X : NormalizedRootStage (p := p) N Q) :=
  prequotientUnits (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ (rootOrbit X)

/-- Actual fixed functions whose divisors are nonnegative integral multiples
of the ACTUAL chosen q-root divisor. -/
def stageQMonoid (X : NormalizedRootStage (p := p) N Q) :
    AddSubmonoid ((NativeB (p := p) (K := K)).obj (rootOrbit X)) where
  carrier := {x | ∃ n : ℕ, (NativeDiv (p := p) (K := K)).app _ x = n • rootDivisor X}
  zero_mem' := ⟨0, by simp only [map_zero, zero_nsmul]⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    exact ⟨n + m, by rw [map_add, hn, hm, add_nsmul]⟩

/-- The chosen q-root belongs to the actual q monoid with exponent1. -/
def stageQGenerator (X : NormalizedRootStage (p := p) N Q) : stageQMonoid X :=
  ⟨rootFunction X, 1, by simp only [one_nsmul]; rfl⟩

/-- The actual chosen splitting by units and integral q exponents. -/
def splitMap (X : NormalizedRootStage (p := p) N Q) :
    stageUnits X × ℕ →+ stageQMonoid X where
  toFun a := ⟨a.1.1 + a.2 • rootFunction X, a.2, by
    rw [map_add, map_nsmul]
    rw [show (NativeDiv (p := p) (K := K)).app _ a.1.1 = 0 from a.1.2, zero_add]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : (NativeB (p := p) (K := K)).obj (rootOrbit X)) + 0 • rootFunction X = 0
    rw [zero_nsmul, add_zero]
  map_add' a b := by
    apply Subtype.ext
    change (a.1.1 + b.1.1) + (a.2 + b.2) • rootFunction X =
      (a.1.1 + a.2 • rootFunction X) + (b.1.1 + b.2 • rootFunction X)
    rw [add_nsmul]
    ac_rfl

/-- Positivity of the genuine q divisor makes its exponent unique. -/
theorem root_exponent_injective (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) :
    Function.Injective (fun n : ℕ => n • rootDivisor X) := by
  intro n m h
  have hr := congrArg (fun z : PAdicGalois.gammaQ => (z : ℝ)) h
  simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul] at hr
  have he : (n : ℝ) = (m : ℝ) := mul_right_cancel₀ (ne_of_gt (rootDivisor_pos hQ X)) hr
  exact Nat.cast_injective he

/-- The source splitting is injective on the actual fixed functions. -/
theorem splitMap_injective (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) : Function.Injective (splitMap X) := by
  rintro ⟨u, n⟩ ⟨v, m⟩ h
  have he := congrArg (fun z : stageQMonoid X =>
    (NativeDiv (p := p) (K := K)).app _ z.1) h
  change (NativeDiv (p := p) (K := K)).app _ (u.1 + n • rootFunction X) =
    (NativeDiv (p := p) (K := K)).app _ (v.1 + m • rootFunction X) at he
  rw [map_add, map_add, map_nsmul, map_nsmul] at he
  have hu : (NativeDiv (p := p) (K := K)).app _ u.1 = 0 := u.2
  have hv : (NativeDiv (p := p) (K := K)).app _ v.1 = 0 := v.2
  rw [hu, hv, zero_add, zero_add] at he
  have hnm := root_exponent_injective hQ X he
  subst m
  apply Prod.ext
  · apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val h)
  · rfl

/-- Every actual function with such a divisor is literally a fixed unit
plus the selected root power; no extra arithmetic surjectivity premise. -/
theorem splitMap_surjective (X : NormalizedRootStage (p := p) N Q) :
    Function.Surjective (splitMap X) := by
  rintro ⟨x, n, hn⟩
  let u : stageUnits X := ⟨x - n • rootFunction X, by
    change (NativeDiv (p := p) (K := K)).app _ (x - n • rootFunction X) = 0
    rw [map_sub, map_nsmul, hn]
    exact sub_self _⟩
  refine ⟨(u, n), ?_⟩
  apply Subtype.ext
  exact sub_add_cancel x (n • rootFunction X)

/-- The literal source unit-times-q-power splitting at the actual H stage. -/
def splitEquiv (hQ : ‖(Q : K)‖ < 1) (X : NormalizedRootStage (p := p) N Q) :
    stageUnits X × ℕ ≃+ stageQMonoid X :=
  AddEquiv.ofBijective (splitMap X) ⟨splitMap_injective hQ X, splitMap_surjective X⟩

/-- Pullback on the actual fixed prequotient units. -/
def unitPullback (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : stageUnits Y →+ stageUnits X where
  toFun u := ⟨(NativeB (p := p) (K := K)).pb f u.1, by
    change (NativeDiv (p := p) (K := K)).app _ ((NativeB (p := p) (K := K)).pb f u.1) = 0
    rw [(NativeDiv (p := p) (K := K)).natural]
    exact u.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' u v := Subtype.ext (map_add _ _ _)

/-- The exact actual unit cocycle of chosen root splittings along an orbit
arrow. It is NOT discarded before the own-stage mu quotient. -/
def orbitRootTwist (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : stageUnits X :=
  ⟨(NativeB (p := p) (K := K)).pb f (rootFunction Y) - rootFunction X, by
    change (NativeDiv (p := p) (K := K)).app _
      ((NativeB (p := p) (K := K)).pb f (rootFunction Y) - rootFunction X) = 0
    rw [map_sub, (NativeDiv (p := p) (K := K)).natural]
    change rootDivisor Y - rootDivisor X = 0
    rw [rootDivisor_independent hN Y X, sub_self]⟩

/-- Its order divides the original normalization order N. -/
theorem orbitRootTwist_nsmul (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : N • orbitRootTwist hN X Y f = 0 := by
  apply Subtype.ext
  change N • ((NativeB (p := p) (K := K)).pb f (rootFunction Y) - rootFunction X) = 0
  rw [nsmul_sub, ← map_nsmul, rootFunction_nsmul, rootFunction_nsmul,
    baseFunction_pullback, sub_self]

/-- Thus the genuine unit cocycle lies in the OWN fixed unit group's full
mu subgroup, with no ambient postquotient invariant identification. -/
theorem orbitRootTwist_torsion (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) :
    orbitRootTwist hN X Y f ∈ AddCommGroup.torsion (stageUnits X) :=
  isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, orbitRootTwist_nsmul hN X Y f⟩

/-- Full actual orbit-base pullback on the split-q monoids. -/
def qPullback (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : stageQMonoid Y →+ stageQMonoid X where
  toFun x := ⟨(NativeB (p := p) (K := K)).pb f x.1, by
    obtain ⟨n, hn⟩ := x.2
    refine ⟨n, ?_⟩
    rw [(NativeDiv (p := p) (K := K)).natural]
    change (NativeDiv (p := p) (K := K)).app _ x.1 = n • rootDivisor X
    rw [hn, rootDivisor_independent hN Y X]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- Pullback in splitting coordinates retains the actual unit cocycle. -/
theorem qPullback_split (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) (u : stageUnits Y) (n : ℕ) :
    qPullback hN X Y f (splitMap Y (u, n)) =
      splitMap X (unitPullback X Y f u + n • orbitRootTwist hN X Y f, n) := by
  apply Subtype.ext
  change (NativeB (p := p) (K := K)).pb f (u.1 + n • rootFunction Y) =
    ((NativeB (p := p) (K := K)).pb f u.1 +
      n • ((NativeB (p := p) (K := K)).pb f (rootFunction Y) - rootFunction X)) +
      n • rootFunction X
  rw [map_add, map_nsmul, nsmul_sub]
  abel

/-- The actual own-stage mu q-monoid is the IMAGE of the prequotient
q-monoid; it is not invariants of an ambient quotient. -/
def stageMuQMonoid (X : NormalizedRootStage (p := p) N Q) :
    AddSubmonoid ((actualBMu p K PAdicGalois.gammaQ).obj (rootOrbit X)) :=
  (stageQMonoid X).map (muMap (NativeB (p := p) (K := K)) (rootOrbit X))

/-- The actual q generator lies in that correct own-stage image. -/
theorem rootMu_mem (X : NormalizedRootStage (p := p) N Q) : rootMu X ∈ stageMuQMonoid X :=
  ⟨rootFunction X, (stageQGenerator X).2, rfl⟩

/-- Actual base pullbacks induce maps on those prequotient images. -/
def muQPullback (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : stageMuQMonoid Y →+ stageMuQMonoid X where
  toFun x := ⟨(actualBMu p K PAdicGalois.gammaQ).pb f x.1, by
    obtain ⟨u, hu, he⟩ := x.2
    rw [← he]
    exact ⟨(NativeB (p := p) (K := K)).pb f u,
      (qPullback hN X Y f ⟨u, hu⟩).2, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- The marked generator is retained on the actual image q-monoid. -/
theorem muQPullback_generator (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) :
    muQPullback hN X Y f ⟨rootMu Y, rootMu_mem Y⟩ = ⟨rootMu X, rootMu_mem X⟩ := by
  apply Subtype.ext
  exact rootMu_pullback hN X Y f

/-- Pullback preserves identity in the actual prequotient q monoids. -/
theorem qPullback_id (hN : 0 < N) (X : NormalizedRootStage (p := p) N Q)
    (x : stageQMonoid X) : qPullback hN X X (𝟙 _) x = x := by
  apply Subtype.ext
  exact (NativeB (p := p) (K := K)).pb_id _ x.1

/-- The actual contravariant q-monoid transport obeys composition. -/
theorem qPullback_comp (hN : 0 < N) (X Y Z : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) (g : rootOrbit Y ⟶ rootOrbit Z)
    (x : stageQMonoid Z) :
    qPullback hN X Z (f ≫ g) x = qPullback hN X Y f (qPullback hN Y Z g x) := by
  apply Subtype.ext
  exact (NativeB (p := p) (K := K)).pb_comp f g x.1

/-- Identity survives the correct own-stage image quotient. -/
theorem muQPullback_id (hN : 0 < N) (X : NormalizedRootStage (p := p) N Q)
    (x : stageMuQMonoid X) : muQPullback hN X X (𝟙 _) x = x := by
  apply Subtype.ext
  exact (actualBMu p K PAdicGalois.gammaQ).pb_id _ x.1

/-- Composition survives the correct own-stage image quotient. -/
theorem muQPullback_comp (hN : 0 < N) (X Y Z : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) (g : rootOrbit Y ⟶ rootOrbit Z)
    (x : stageMuQMonoid Z) :
    muQPullback hN X Z (f ≫ g) x = muQPullback hN X Y f (muQPullback hN Y Z g x) := by
  apply Subtype.ext
  exact (actualBMu p K PAdicGalois.gammaQ).pb_comp f g x.1

/-- The source units after mu are the IMAGE of actual fixed units. -/
abbrev stageMuUnits (X : NormalizedRootStage (p := p) N Q) :=
  muUnitImage (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ (rootOrbit X)

/-- Such actual unit images lie in the actual q-monoid image with exponent0. -/
theorem stageMuUnits_mem (X : NormalizedRootStage (p := p) N Q) (u : stageMuUnits X) :
    u.1 ∈ stageMuQMonoid X := by
  obtain ⟨v, hv, he⟩ := u.2
  refine ⟨v, ⟨0, ?_⟩, he⟩
  rw [zero_nsmul]
  exact hv

/-- The exact native divisor of each such unit image is zero. -/
theorem stageMuUnits_divisor (X : NormalizedRootStage (p := p) N Q) (u : stageMuUnits X) :
    (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
      (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app _ u.1 = 0 := by
  have hu := u.2
  change u.1 ∈ muUnitImage (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ (rootOrbit X) at hu
  rw [muUnitImage_eq_ker_div] at hu
  exact hu

/-- The genuine split q-monoid after its own-stage mu quotient. -/
def muSplitMap (X : NormalizedRootStage (p := p) N Q) :
    stageMuUnits X × ℕ →+ stageMuQMonoid X where
  toFun a := ⟨a.1.1 + a.2 • rootMu X,
    (stageMuQMonoid X).add_mem (stageMuUnits_mem X a.1)
      ((stageMuQMonoid X).nsmul_mem (rootMu_mem X) a.2)⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : (actualBMu p K PAdicGalois.gammaQ).obj (rootOrbit X)) + 0 • rootMu X = 0
    rw [zero_nsmul, add_zero]
  map_add' a b := by
    apply Subtype.ext
    change (a.1.1 + b.1.1) + (a.2 + b.2) • rootMu X =
      (a.1.1 + a.2 • rootMu X) + (b.1.1 + b.2 • rootMu X)
    rw [add_nsmul]
    ac_rfl

/-- Own-stage unit quotienting does not identify distinct q exponents. -/
theorem muSplitMap_injective (hQ : ‖(Q : K)‖ < 1)
    (X : NormalizedRootStage (p := p) N Q) : Function.Injective (muSplitMap X) := by
  rintro ⟨u, n⟩ ⟨v, m⟩ h
  let d := (divGalMu (PAdicGalois.GK p K) (PAdicGalois.ord p)
    (PAdicGalois.ord_smul p K) PAdicGalois.gammaQ).app (rootOrbit X)
  have he := congrArg (fun z : stageMuQMonoid X => d z.1) h
  change d (u.1 + n • rootMu X) = d (v.1 + m • rootMu X) at he
  rw [map_add, map_add, map_nsmul, map_nsmul] at he
  rw [show d u.1 = 0 from stageMuUnits_divisor X u,
    show d v.1 = 0 from stageMuUnits_divisor X v, zero_add, zero_add] at he
  have hnm := root_exponent_injective hQ X he
  subst m
  apply Prod.ext
  · apply Subtype.ext
    exact add_right_cancel (congrArg Subtype.val h)
  · rfl

/-- Every actual q-image has an actual prequotient unit representative. -/
theorem muSplitMap_surjective (X : NormalizedRootStage (p := p) N Q) :
    Function.Surjective (muSplitMap X) := by
  rintro ⟨x, hx⟩
  obtain ⟨v, hv, he⟩ := hx
  obtain ⟨⟨u, n⟩, hsplit⟩ := splitMap_surjective X ⟨v, hv⟩
  let um : stageMuUnits X := ⟨muMap (NativeB (p := p) (K := K)) _ u.1, u.1, u.2, rfl⟩
  refine ⟨(um, n), ?_⟩
  apply Subtype.ext
  have h := congrArg (fun z : stageQMonoid X => muMap (NativeB (p := p) (K := K)) _ z.1) hsplit
  change muMap (NativeB (p := p) (K := K)) _ (u.1 + n • rootFunction X) =
    muMap (NativeB (p := p) (K := K)) _ v at h
  rw [map_add, map_nsmul] at h
  exact h.trans he

/-- Exact source splitting also after correct invariant-first mu quotient. -/
def muSplitEquiv (hQ : ‖(Q : K)‖ < 1) (X : NormalizedRootStage (p := p) N Q) :
    stageMuUnits X × ℕ ≃+ stageMuQMonoid X :=
  AddEquiv.ofBijective (muSplitMap X) ⟨muSplitMap_injective hQ X, muSplitMap_surjective X⟩

/-- Actual own-stage unit-image pullback along every retained orbit arrow. -/
def muUnitPullback (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) : stageMuUnits Y →+ stageMuUnits X where
  toFun u := ⟨(actualBMu p K PAdicGalois.gammaQ).pb f u.1, by
    obtain ⟨v, hv, he⟩ := u.2
    rw [← he]
    exact ⟨(NativeB (p := p) (K := K)).pb f v,
      (unitPullback X Y f ⟨v, hv⟩).2, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' u v := Subtype.ext (map_add _ _ _)

/-- The source mu splitting is compatible with every actual orbit-base
pullback: the prequotient torsion cocycle has now been correctly removed. -/
theorem muQPullback_split (hN : 0 < N) (X Y : NormalizedRootStage (p := p) N Q)
    (f : rootOrbit X ⟶ rootOrbit Y) (u : stageMuUnits Y) (n : ℕ) :
    muQPullback hN X Y f (muSplitMap Y (u, n)) =
      muSplitMap X (muUnitPullback X Y f u, n) := by
  apply Subtype.ext
  change (actualBMu p K PAdicGalois.gammaQ).pb f (u.1 + n • rootMu Y) =
    (actualBMu p K PAdicGalois.gammaQ).pb f u.1 + n • rootMu X
  rw [map_add, map_nsmul, rootMu_pullback hN X Y f]

end Iut.SourceFaithful.ActualFixedStageQMonoid
