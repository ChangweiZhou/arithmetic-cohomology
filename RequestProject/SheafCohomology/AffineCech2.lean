module

public import RequestProject.SheafCohomology.AffineCech

/-!
# Vanishing of Čech `H²` of the structure sheaf on a standard affine cover

Let `U` be an affine open of a scheme `X` and let `f_i ∈ Γ(X, U)` (finitely many) generate the
unit ideal. Write `D_i = D(f_i)`. Every Čech 2-cocycle of `𝒪_X` on the cover `{D_i}` is a
coboundary (`affine_cech2_cocycle_is_coboundary`): if `e_{ijk} ∈ Γ(D_i ∩ D_j ∩ D_k)` satisfies

  `e_{jkl} - e_{ikl} + e_{ijl} - e_{ijk} = 0`   on `D_i ∩ D_j ∩ D_k ∩ D_l`,

then `e_{ijk} = a_{ij} + a_{jk} - a_{ik}` for some `a_{ij} ∈ Γ(D_i ∩ D_j)`.

The proof is the degree-two version of the partition-of-unity argument of `AffineCech.lean`:
extend `f_k^N e_{klm}` to `D_l ∩ D_m`, kill the `f_k`-torsion defects with a further power
`f_k^M`, and glue with `∑ g_k f_k^{N+M} = 1`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom

/-- Closes goals `A ≤ B` between finite intersections of opens. -/
macro "opens_le" : tactic =>
  `(tactic| (intro x hx; simp only [TopologicalSpace.Opens.mem_inf] at hx ⊢; tauto))

variable {X : Scheme.{u}}

/-- **Čech `H²` of `𝒪_X` vanishes on a standard affine cover.** -/
theorem affine_cech2_cocycle_is_coboundary {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*}
    [Finite ι] (f : ι → Γ(X, U)) (hf : Ideal.span (Set.range f) = ⊤)
    (e : ∀ i j k, Γ(X, X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k)))
    (he : ∀ i j k l,
      resO (W' := X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ⊓ X.basicOpen (f l))
          (by opens_le) (e j k l) - resO (by opens_le) (e i k l) +
        resO (by opens_le) (e i j l) - resO inf_le_left (e i j k) = 0) :
    ∃ a : ∀ i j, Γ(X, X.basicOpen (f i) ⊓ X.basicOpen (f j)), ∀ i j k,
      e i j k = resO (by opens_le) (a i j) + resO (by opens_le) (a j k) -
        resO (by opens_le) (a i k) := by
  classical
  haveI := Fintype.ofFinite ι
  have hD2 : ∀ i j, IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j)) := fun i j => by
    have := hU.basicOpen (f i * f j)
    rwa [Scheme.basicOpen_mul] at this
  have hD3 : ∀ i j k,
      IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k)) := fun i j k => by
    have := hU.basicOpen (f i * f j * f k)
    rwa [Scheme.basicOpen_mul, Scheme.basicOpen_mul] at this
  have hle2 : ∀ l m, X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U :=
    fun l m => inf_le_left.trans (X.basicOpen_le _)
  have hle3 : ∀ l m n, X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f n) ≤ U :=
    fun l m n => inf_le_left.trans (hle2 l m)
  -- Step 1: extend `f_k^n e_{klm}` to `D_l ∩ D_m`.
  have ext : ∀ k l m, ∃ (n : ℕ) (y : Γ(X, X.basicOpen (f l) ⊓ X.basicOpen (f m))),
      resO inf_le_left y = resO (inf_le_right.trans (X.basicOpen_le (f k))) (f k) ^ n *
        resO (W := X.basicOpen (f k) ⊓ X.basicOpen (f l) ⊓ X.basicOpen (f m)) (by opens_le)
          (e k l m) :=
    fun k l m => exists_extend_pow_mul (hD2 l m) (hle2 l m) (f k) _
  choose n y hy using ext
  obtain ⟨N, hn⟩ : ∃ N, ∀ k l m, n k l m ≤ N :=
    ⟨Finset.univ.sup (fun p : ι × ι × ι => n p.1 p.2.1 p.2.2), fun k l m =>
      Finset.le_sup (f := fun p : ι × ι × ι => n p.1 p.2.1 p.2.2) (Finset.mem_univ (k, l, m))⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ∀ k l m, Γ(X, X.basicOpen (f l) ⊓ X.basicOpen (f m)), ∀ k l m,
      resO (inf_le_left : X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤ _)
          (y' k l m) =
        resO (inf_le_right.trans (X.basicOpen_le (f k))) (f k) ^ N *
          resO (W := X.basicOpen (f k) ⊓ X.basicOpen (f l) ⊓ X.basicOpen (f m)) (by opens_le)
            (e k l m) :=
    ⟨fun k l m => resO (hle2 l m) (f k) ^ (N - n k l m) * y k l m, fun k l m => by
      rw [map_mul, map_pow, resO_resO, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn k l m)]⟩
  -- Step 2: the defects are `f_k`-torsion.
  have tors : ∀ k l m p, ∃ M : ℕ,
      resO (hle3 l m p) (f k) ^ M *
        (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p)) (by opens_le)
            (y' k m p) - resO (by opens_le) (y' k l p) + resO inf_le_left (y' k l m) -
          resO (hle3 l m p) (f k) ^ N * e l m p) = 0 := by
    intro k l m p
    apply exists_pow_mul_eq_zero_of_res (hD3 l m p) _ (f k)
    have e1 := congrArg (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p) ⊓
      X.basicOpen (f k)) (by opens_le)) (hy' k m p)
    have e2 := congrArg (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p) ⊓
      X.basicOpen (f k)) (by opens_le)) (hy' k l p)
    have e3 := congrArg (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p) ⊓
      X.basicOpen (f k)) (by opens_le)) (hy' k l m)
    have e4 := congrArg (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p) ⊓
      X.basicOpen (f k)) (by opens_le)) (he k l m p)
    simp only [map_mul, map_pow, map_add, map_sub, map_zero, resO_resO] at e1 e2 e3 e4
    simp only [map_sub, map_add, map_mul, map_pow, resO_resO]
    rw [e1, e2, e3]
    linear_combination (-(resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p) ⊓
      X.basicOpen (f k)) (by opens_le) (f k) ^ N)) * e4
  choose M hM using tors
  obtain ⟨M', hM'le⟩ : ∃ M', ∀ k l m p, M k l m p ≤ M' :=
    ⟨Finset.univ.sup (fun q : ι × ι × ι × ι => M q.1 q.2.1 q.2.2.1 q.2.2.2), fun k l m p =>
      Finset.le_sup (f := fun q : ι × ι × ι × ι => M q.1 q.2.1 q.2.2.1 q.2.2.2)
        (Finset.mem_univ (k, l, m, p))⟩
  have hM' : ∀ k l m p,
      resO (hle3 l m p) (f k) ^ M' *
        (resO (W' := X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f p)) (by opens_le)
            (y' k m p) - resO (by opens_le) (y' k l p) + resO inf_le_left (y' k l m)) =
      resO (hle3 l m p) (f k) ^ (N + M') * e l m p := by
    intro k l m p
    rw [← sub_eq_zero, show N + M' = M' + N from add_comm _ _, pow_add, mul_assoc, ← mul_sub,
      ← Nat.sub_add_cancel (hM'le k l m p), pow_add, mul_assoc, hM, mul_zero]
  -- Step 3: partition of unity.
  obtain ⟨g, hg⟩ : ∃ g : ι → Γ(X, U), ∑ k, g k * f k ^ (N + M') = 1 := by
    have h := Ideal.span_pow_eq_top _ hf (N + M')
    rw [← Set.range_comp] at h
    have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range ((fun x => x ^ (N + M')) ∘ f)) := by
      rw [h]; trivial
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    exact ⟨g, hg⟩
  refine ⟨fun l m => ∑ k, resO (hle2 l m) (g k * f k ^ M') * y' k l m, fun l m p => ?_⟩
  have hsum := congrArg (resO (hle3 l m p)) hg
  rw [map_one, map_sum] at hsum
  simp only [map_sum, map_mul, map_pow, resO_resO, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  calc e l m p = (∑ k, resO (hle3 l m p) (g k * f k ^ (N + M'))) * e l m p := by
        rw [hsum, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, mul_assoc, ← hM' k l m p]
      ring

end ArithCoh.SheafCoh
