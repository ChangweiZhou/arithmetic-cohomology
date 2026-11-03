import RequestProject.Deligne.FRR.ZChartSectionsOn

/-! # Chart sections over a basic open of an affine `W` (worker wF1, row Z15 `hdual`, (R2) `hglue`)

`X` integral, `Vᵢ ∋ η` covering `X`, `φ : ι → K(X)ˣ` whose ratios are regular on overlaps (`hgt`; for a chart
cocycle, `φᵢ = germ gᵢⱼ · φⱼ`, and for `φ⁻¹` with `gⱼᵢ`), `L_W(φ) = frrZRatOn`:
* `frrZ_germ_basicOpen_clear` (localization `Γ(D(x₀)) = Γ(D)_{x₀}` on an affine `D`);
* `frrZ_exists_refinement` (finitely many basic opens `D(hₚ)` of an affine `W`, each in some `V_{i p}`),
  **`frrZRatOn_of_refinement`** (membership in `L_W(φ)` tested on them);
* **`frrZRatOn_basicOpen_iff`**: `L_{D(x₀)}(φ) = ⋃ₙ x₀⁻ⁿ L_W(φ)` (uniform `N` from the finite refinement);
* **`frrZRatOn_exists_ne_zero`**: `L_W(φ) ≠ 0` on an affine `W` (`f = ∏ bₖ`, `φ_{i k} = aₖ / bₖ`).
On `X`: `W = V₀`, `x₀ = ℓ₁/ℓ₀`, `D(x₀) = V₀ ⊓ V₁` gives `hglue` of `zd_lattice_model_exists`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type}

/-- **Clearing `x₀` on an affine `D`**: a section over `D(x₀)` times a power of `x₀` is a section over `D`. -/
theorem frrZ_germ_basicOpen_clear {D : X.Opens} (hD : IsAffineOpen D) (x₀ : Γ(X, D))
    (hη : genericPoint X ∈ X.basicOpen x₀) (t : Γ(X, X.basicOpen x₀)) :
    ∃ (n : ℕ) (a : Γ(X, D)), frrZGerm _ hη t * frrZGerm D (X.basicOpen_le x₀ hη) x₀ ^ n =
      frrZGerm D (X.basicOpen_le x₀ hη) a := by
  haveI := hD.isLocalization_basicOpen x₀
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers x₀) t
  refine ⟨n, a, ?_⟩
  have h' := congrArg (frrZGerm _ hη) h
  rw [map_mul] at h'
  have e : ∀ b : Γ(X, D), frrZGerm _ hη (algebraMap Γ(X, D) Γ(X, X.basicOpen x₀) b) =
      frrZGerm D (X.basicOpen_le x₀ hη) b := fun b => frrZGerm_res (X.basicOpen_le x₀) hη b
  rw [e, e, map_pow] at h'
  exact h'

variable (V : ι → X.Opens) (hV : ∀ i, genericPoint X ∈ V i) {φ : ι → X.functionFieldˣ}
  (hgt : ∀ i j, ∃ t : Γ(X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : X.functionField) = φ i)

omit [IsIntegral X] in
/-- **A finite refinement of the `Vᵢ` on an affine `W` by basic opens `D(hₚ) ⊆ V_{i p}` of `W`.** -/
theorem frrZ_exists_refinement (hcov : ∀ x : X, ∃ i, x ∈ V i) {W : X.Opens} (hW : IsAffineOpen W) :
    ∃ (T : Finset W) (ii : W → ι) (hh : W → Γ(X, W)), (∀ p, X.basicOpen (hh p) ≤ V (ii p)) ∧
      (∀ p, p.1 ∈ X.basicOpen (hh p)) ∧ ∀ y ∈ W, ∃ k ∈ T, y ∈ X.basicOpen (hh k) := by
  have hloc : ∀ p : W, ∃ (i : ι) (h : Γ(X, W)), X.basicOpen h ≤ V i ∧ p.1 ∈ X.basicOpen h := fun p => by
    obtain ⟨i, hi⟩ := hcov p.1
    obtain ⟨h, h1, h2⟩ := hW.exists_basicOpen_le (V := V i) ⟨p.1, hi⟩ p.2
    exact ⟨i, h, h1, h2⟩
  choose ii hh hhV hhp using hloc
  obtain ⟨T, hT⟩ := hW.isCompact.elim_finite_subcover (fun p => (X.basicOpen (hh p) : Set X))
    (fun p => (X.basicOpen (hh p)).isOpen) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hhp _⟩)
  exact ⟨T, ii, hh, hhV, hhp, fun y hy => by
    obtain ⟨k, hk, hyk⟩ := Set.mem_iUnion₂.mp (hT hy)
    exact ⟨k, hk, hyk⟩⟩

include hgt in
/-- **Membership in `L_W(φ)` tested on a finite refinement**: `f φ_{i k} ∈ germ Γ(D(hₖ))` for all `k ∈ T`. -/
theorem frrZRatOn_of_refinement {W : X.Opens} (hηW : genericPoint X ∈ W) (T : Finset W) (ii : W → ι)
    (hh : W → Γ(X, W)) (hhV : ∀ p, X.basicOpen (hh p) ≤ V (ii p)) (hηk : ∀ p, genericPoint X ∈ X.basicOpen (hh p))
    (hT : ∀ y ∈ W, ∃ k ∈ T, y ∈ X.basicOpen (hh k)) (f : X.functionField)
    (hloc : ∀ k ∈ T, ∃ a : Γ(X, X.basicOpen (hh k)), frrZGerm _ (hηk k) a = f * φ (ii k)) :
    f ∈ frrZRatOn V hV W hηW φ := fun i => by
  have hU : genericPoint X ∈ W ⊓ V i := ⟨hηW, hV i⟩
  refine frrZ_germ_mem_of_cover hU (fun k : T => X.basicOpen (hh k.1))
    (fun y hy => by
      obtain ⟨k, hk, hyk⟩ := hT y hy.1
      exact ⟨⟨k, hk⟩, hyk⟩) _ fun k hk => ?_
  obtain ⟨a, ha⟩ := hloc k.1 k.2
  obtain ⟨t, ht⟩ := hgt i (ii k.1)
  have h1 : W ⊓ V i ⊓ X.basicOpen (hh k.1) ≤ X.basicOpen (hh k.1) := inf_le_right
  have h2 : W ⊓ V i ⊓ X.basicOpen (hh k.1) ≤ V i ⊓ V (ii k.1) :=
    le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans (hhV k.1))
  refine ⟨resO h1 a * resO h2 t, ?_⟩
  rw [map_mul, frrZGerm_res, frrZGerm_res, ha, ← ht]
  ring

include hgt in
/-- **`L_{D(x₀)}(φ) = ⋃ₙ x₀⁻ⁿ L_W(φ)`** for `W` affine, `x₀ ∈ Γ(W)`. -/
theorem frrZRatOn_basicOpen_iff (hcov : ∀ x : X, ∃ i, x ∈ V i) {W : X.Opens} (hW : IsAffineOpen W)
    (x₀ : Γ(X, W)) (hη : genericPoint X ∈ X.basicOpen x₀) (f : X.functionField) :
    f ∈ frrZRatOn V hV (X.basicOpen x₀) hη φ ↔
      ∃ N : ℕ, frrZGerm W (X.basicOpen_le x₀ hη) x₀ ^ N * f ∈ frrZRatOn V hV W (X.basicOpen_le x₀ hη) φ := by
  have hηW := X.basicOpen_le x₀ hη
  constructor
  · intro hf
    obtain ⟨T, ii, hh, hhV, hhp, hT⟩ := frrZ_exists_refinement V hcov hW
    have hηk : ∀ p : W, genericPoint X ∈ X.basicOpen (hh p) := fun p => frrZ_generic_mem (hhp p)
    -- clear `x₀` on each `D(hₖ)`
    have hclear : ∀ p : W, ∃ (n : ℕ) (a : Γ(X, X.basicOpen (hh p))),
        f * φ (ii p) * frrZGerm W hηW x₀ ^ n = frrZGerm _ (hηk p) a := fun p => by
      let xk : Γ(X, X.basicOpen (hh p)) := resO (X.basicOpen_le _) x₀
      have hbo : X.basicOpen xk = X.basicOpen (hh p) ⊓ X.basicOpen x₀ := Scheme.basicOpen_res _ _ _
      have hηx : genericPoint X ∈ X.basicOpen xk := hbo ▸ ⟨hηk p, hη⟩
      obtain ⟨t, ht⟩ := hf (ii p)
      have hle : X.basicOpen xk ≤ X.basicOpen x₀ ⊓ V (ii p) :=
        hbo.le.trans (le_inf inf_le_right (inf_le_left.trans (hhV p)))
      obtain ⟨n, a, ha⟩ := frrZ_germ_basicOpen_clear (hW.basicOpen (hh p)) xk hηx (resO hle t)
      refine ⟨n, a, ?_⟩
      rw [← ha, frrZGerm_res, ht, frrZGerm_res]
    choose n a ha using hclear
    refine ⟨T.sup n, frrZRatOn_of_refinement V hV hgt hηW T ii hh hhV hηk hT _ fun k hk => ?_⟩
    have h3 : X.basicOpen (hh k) ≤ W := X.basicOpen_le _
    refine ⟨a k * resO h3 (x₀ ^ (T.sup n - n k)), ?_⟩
    rw [map_mul, frrZGerm_res, ← ha, map_pow, mul_assoc (f * _), ← pow_add,
      Nat.add_sub_cancel' (Finset.le_sup hk)]
    ring
  · rintro ⟨N, hN⟩
    have hres := frrZRatOn_mono V hV (X.basicOpen_le x₀) hη φ hN
    obtain ⟨u, hu⟩ : IsUnit (resO (X.basicOpen_le x₀) x₀) := X.toRingedSpace.isUnit_res_basicOpen x₀
    have hgu : frrZGerm _ hη (u : Γ(X, X.basicOpen x₀)) = frrZGerm W hηW x₀ := by
      rw [hu]; exact frrZGerm_res _ hη x₀
    have := frrZRatOn_germ_mul V hV hη φ ((u⁻¹ : (Γ(X, X.basicOpen x₀))ˣ) ^ N : Γ(X, X.basicOpen x₀)) hres
    rwa [map_pow, ← mul_assoc, ← mul_pow, ← hgu, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul] at this

include hgt in
/-- **A nonzero section on an affine `W`**: `f = ∏ₖ bₖ` for `φ_{i k} = aₖ / bₖ` with `aₖ, bₖ ∈ Γ(W)`. -/
theorem frrZRatOn_exists_ne_zero (hcov : ∀ x : X, ∃ i, x ∈ V i) {W : X.Opens} (hW : IsAffineOpen W)
    (hηW : genericPoint X ∈ W) : ∃ f : X.functionField, f ≠ 0 ∧ f ∈ frrZRatOn V hV W hηW φ := by
  classical
  obtain ⟨T, ii, hh, hhV, hhp, hT⟩ := frrZ_exists_refinement V hcov hW
  have hηk : ∀ p : W, genericPoint X ∈ X.basicOpen (hh p) := fun p => frrZ_generic_mem (hhp p)
  haveI : Nonempty W := ⟨⟨_, hηW⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen X W hW
  have hfr : ∀ p : W, ∃ a b : Γ(X, W), frrZGerm W hηW b ≠ 0 ∧
      (φ (ii p) : X.functionField) * frrZGerm W hηW b = frrZGerm W hηW a := fun p => by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, W)) (φ (ii p) : X.functionField)
    have hb0 : frrZGerm W hηW b ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := X.functionField) hb
    refine ⟨a, b, hb0, ?_⟩
    rw [← hab]
    exact div_mul_cancel₀ _ hb0
  choose a b hb hab using hfr
  refine ⟨∏ k ∈ T, frrZGerm W hηW (b k), Finset.prod_ne_zero_iff.mpr fun k _ => hb k,
    frrZRatOn_of_refinement V hV hgt hηW T ii hh hhV hηk hT _ fun k hk => ?_⟩
  refine ⟨resO (X.basicOpen_le _) (a k * ∏ j ∈ T.erase k, b j), ?_⟩
  rw [frrZGerm_res, map_mul, map_prod, ← hab, ← Finset.mul_prod_erase T _ hk]
  ring

end ArithCoh.Deligne.FRR
