import RequestProject.Geometry.TwoChartGluing
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! REUSE COPY. Verbatim copy of `RequestProject/SheafCohomology/AffineCech.lean` (sha256 c3b9355722e22443d939adf1b149c0982df18ae424238c99829926e4044ce22f at codex/mumford-branch 83eb35d2).
The original does NOT compile at this pin: it uses `IsAffineOpen`,
`exists_eq_pow_mul_of_isAffineOpen` and
`exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen` without importing
`Mathlib.AlgebraicGeometry.AffineScheme`, `...Morphisms.QuasiSeparated` and `...Morphisms.QuasiCompact`.
Changes: those three imports added, plain (non-module) file, namespace `ArithCoh.UWReuse`. -/


/-!
# Vanishing of Čech `H¹` of the structure sheaf on a standard affine cover

Let `U` be an affine open of a scheme `X`, and let `f₁, …, f_m ∈ Γ(X, U)` generate the unit
ideal, so that the basic opens `D(f_i)` cover `U`. Every Čech 1-cocycle of `𝒪_X` on the cover
`{D(f_i)}` is a coboundary (`affine_cech_cocycle_is_coboundary`).

This is the classical partition-of-unity argument:

* extend `f_k^N c_{kl}` from `D(f_k) ∩ D(f_l)` to `D(f_l)`;
* kill the `f_k`-torsion discrepancies by a further power `f_k^M`;
* glue with `∑ g_k f_k^{N+M} = 1`.

The localization facts come from Mathlib: `exists_eq_pow_mul_of_isAffineOpen` and
`exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen`.
-/


noncomputable section

universe u

namespace ArithCoh.UWReuse

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom

variable {X : Scheme.{u}}

/-- Extension from `V ∩ D(h)` to `V` after multiplying by a power of `h` (for `V` affine). -/
lemma exists_extend_pow_mul {U V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U) (h : Γ(X, U))
    (x : Γ(X, V ⊓ X.basicOpen h)) :
    ∃ (n : ℕ) (y : Γ(X, V)),
      resO inf_le_left y = resO (inf_le_right.trans (X.basicOpen_le h)) h ^ n * x := by
  have hb : X.basicOpen (resO hVU h) = V ⊓ X.basicOpen h := X.basicOpen_res h (homOfLE hVU).op
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV (resO hVU h)
    (resO (le_of_eq hb) x)
  refine ⟨n, y, ?_⟩
  have := congrArg (resO (le_of_eq hb.symm)) hy
  change resO _ (resO _ y) = resO _ (resO _ (resO hVU h) ^ n * resO _ x) at this
  simp only [map_mul, map_pow, resO_resO, resO_refl] at this
  exact this

/-- `f`-torsion: a section on affine `V` vanishing on `V ∩ D(h)` is killed by a power of `h`. -/
lemma exists_pow_mul_eq_zero_of_res {U V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U)
    (h : Γ(X, U)) (x : Γ(X, V)) (hx : resO (inf_le_left : V ⊓ X.basicOpen h ≤ V) x = 0) :
    ∃ n : ℕ, resO hVU h ^ n * x = 0 := by
  have hb : X.basicOpen (resO hVU h) = V ⊓ X.basicOpen h := X.basicOpen_res h (homOfLE hVU).op
  apply exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hV
  have := congrArg (resO (le_of_eq hb)) hx
  simp only [resO_resO, map_zero] at this
  exact this

/-- **Čech `H¹` of `𝒪_X` vanishes on a standard affine cover.** -/
theorem affine_cech_cocycle_is_coboundary {U : X.Opens} (hU : IsAffineOpen U) {ι : Type*}
    [Finite ι] (f : ι → Γ(X, U)) (hf : Ideal.span (Set.range f) = ⊤)
    (c : ∀ i j, Γ(X, X.basicOpen (f i) ⊓ X.basicOpen (f j)))
    (hc : ∀ i j k,
      resO (inf_le_left : X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ≤ _) (c i j) +
        resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
      resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)) :
    ∃ b : ∀ i, Γ(X, X.basicOpen (f i)), ∀ i j,
      c i j = resO inf_le_right (b j) - resO inf_le_left (b i) := by
  classical
  haveI := Fintype.ofFinite ι
  have hDDa : ∀ i j, IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j)) := fun i j => by
    have := hU.basicOpen (f i * f j)
    rwa [Scheme.basicOpen_mul] at this
  -- Step 1: extend `f_k^n c_{kl}` to `D(f_l)`.
  have ext : ∀ k l, ∃ (n : ℕ) (y : Γ(X, X.basicOpen (f l))),
      resO inf_le_left y = resO (inf_le_right.trans (X.basicOpen_le (f k))) (f k) ^ n *
        resO (le_inf inf_le_right inf_le_left) (c k l) :=
    fun k l => exists_extend_pow_mul (hU.basicOpen (f l)) (X.basicOpen_le _) (f k) _
  choose n y hy using ext
  obtain ⟨N, hn⟩ : ∃ N, ∀ k l, n k l ≤ N :=
    ⟨Finset.univ.sup (fun p : ι × ι => n p.1 p.2), fun k l =>
      Finset.le_sup (f := fun p : ι × ι => n p.1 p.2) (Finset.mem_univ (k, l))⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ∀ k l, Γ(X, X.basicOpen (f l)), ∀ k l,
      resO (inf_le_left : X.basicOpen (f l) ⊓ X.basicOpen (f k) ≤ _) (y' k l) =
        resO (inf_le_right.trans (X.basicOpen_le (f k))) (f k) ^ N *
          resO (le_inf inf_le_right inf_le_left) (c k l) :=
    ⟨fun k l => resO (X.basicOpen_le (f l)) (f k) ^ (N - n k l) * y k l, fun k l => by
      rw [map_mul, map_pow, resO_resO, hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn k l)]⟩
  -- Step 2: the discrepancies are `f_k`-torsion.
  have tors : ∀ k l m, ∃ M : ℕ,
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ M *
        (resO inf_le_right (y' k m) - resO inf_le_left (y' k l) -
          resO (inf_le_left.trans (X.basicOpen_le (f l))) (f k) ^ N * c l m) = 0 := by
    intro k l m
    apply exists_pow_mul_eq_zero_of_res (hDDa l m) _ (f k)
    have e1 := congrArg (resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f m) ⊓ X.basicOpen (f k))) (hy' k m)
    have e2 := congrArg (resO (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f l) ⊓ X.basicOpen (f k))) (hy' k l)
    have e3 := congrArg (resO (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right) :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f k) ⊓ X.basicOpen (f l) ⊓ X.basicOpen (f m))) (hc k l m)
    simp only [map_mul, map_pow, map_add, resO_resO] at e1 e2 e3
    simp only [map_sub, map_mul, map_pow, resO_resO]
    rw [e1, e2, ← e3]
    ring
  choose M hM using tors
  obtain ⟨M', hM'le⟩ : ∃ M', ∀ k l m, M k l m ≤ M' :=
    ⟨Finset.univ.sup (fun p : ι × ι × ι => M p.1 p.2.1 p.2.2), fun k l m =>
      Finset.le_sup (f := fun p : ι × ι × ι => M p.1 p.2.1 p.2.2) (Finset.mem_univ (k, l, m))⟩
  have hM' : ∀ k l m,
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ M' *
        (resO inf_le_right (y' k m) - resO inf_le_left (y' k l)) =
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ (N + M') * c l m := by
    intro k l m
    rw [← sub_eq_zero, show N + M' = M' + N from add_comm _ _, pow_add, mul_assoc, ← mul_sub,
      ← Nat.sub_add_cancel (hM'le k l m), pow_add, mul_assoc, hM, mul_zero]
  -- Step 3: partition of unity.
  obtain ⟨g, hg⟩ : ∃ g : ι → Γ(X, U), ∑ k, g k * f k ^ (N + M') = 1 := by
    have h := Ideal.span_pow_eq_top _ hf (N + M')
    rw [← Set.range_comp] at h
    have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range ((fun x => x ^ (N + M')) ∘ f)) := by
      rw [h]; trivial
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    exact ⟨g, hg⟩
  refine ⟨fun l => ∑ k, resO (X.basicOpen_le (f l)) (g k * f k ^ M') * y' k l, fun l m => ?_⟩
  have hsum := congrArg (resO (inf_le_left.trans (X.basicOpen_le (f l)) :
    X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U)) hg
  rw [map_one, map_sum] at hsum
  simp only [map_sum, map_mul, map_pow, resO_resO, ← Finset.sum_sub_distrib]
  calc c l m = (∑ k, resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (g k * f k ^ (N + M'))) * c l m := by
        rw [hsum, one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, mul_assoc, ← hM' k l m]
      ring

end ArithCoh.UWReuse
