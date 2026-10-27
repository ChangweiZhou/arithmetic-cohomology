module

public import Mathlib

/-!
# Two small kernels for the IUT III 3.11 → 3.12 comparison

This file does not formalize IUT. It checks two inferences used in
`IndeterminacyQuotientCriticalComparison_Report.md`:

* **The `E upper S` quotient (IUT III, Remark 3.9.5(v), p. 129).** `Collapse S` is
  `(E \ S) ⊔ {⋆_S}` and `collapseMap S` sends every point of `S` to `⋆_S`. For a literal
  subset `H ⊆ E`, the image is the distinguished singleton exactly when `H` is nonempty and
  `H ⊆ S`. This is stronger than equality of two quotient images, which only says the two
  sets agree off `S` and either both meet `S` or neither does. Singleton equality bounds
  volume by `μ S`, and so does a formal inverse system of nonempty subsets of `S`.
  Arbitrary quotient equality gives no volume bound.
* **Ism-type automorphisms preserve Haar measure (IUT II, Example 1.8(iv), p. 39).** A
  topological additive automorphism of a locally compact group that maps a nonempty compact
  open subset `Λ` onto itself has Haar modulus `1`. So it preserves the Haar measure of every
  set.
-/

@[expose] public section

namespace IndeterminacyQuotientCriticalComparison

open Set MeasureTheory

open scoped Classical

section Collapse

variable {E : Type*}

/-- The set-theoretic quotient `E upper S`: points of `E \ S` are retained, and `none` is the
distinguished point `⋆_S` that all points of `S` are identified with. -/
def Collapse (S : Set E) : Type _ := Option {x : E // x ∉ S}

/-- The quotient map `E → E upper S`. -/
noncomputable def collapseMap (S : Set E) (x : E) : Collapse S :=
  if h : x ∈ S then none else some ⟨x, h⟩

/-- The distinguished singleton `{⋆_S}`, i.e. the image of `S` itself. -/
def star (S : Set E) : Set (Collapse S) := {none}

lemma collapseMap_eq_none_iff {S : Set E} {x : E} : collapseMap S x = none ↔ x ∈ S := by
  unfold collapseMap; split_ifs with h <;> simp [h]

lemma collapseMap_of_not_mem {S : Set E} {x : E} (h : x ∉ S) :
    collapseMap S x = some ⟨x, h⟩ := by
  unfold collapseMap; simp [h]

/-- **Singleton equality is literal containment.** For a literal subset `H` of `E`, the image of
`H` in `E upper S` is the distinguished singleton `{⋆_S}` iff `H` is nonempty and `H ⊆ S`. -/
theorem image_eq_star_iff {S H : Set E} :
    collapseMap S '' H = star S ↔ H.Nonempty ∧ H ⊆ S := by
  constructor
  · intro h
    have hne : (collapseMap S '' H).Nonempty := by rw [h]; exact singleton_nonempty _
    refine ⟨hne.of_image, fun x hx => ?_⟩
    have : collapseMap S x ∈ star S := h ▸ mem_image_of_mem _ hx
    exact collapseMap_eq_none_iff.mp this
  · rintro ⟨⟨y, hy⟩, hsub⟩
    ext z
    simp only [star, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact collapseMap_eq_none_iff.mpr (hsub hx)
    · rintro rfl; exact ⟨y, hy, collapseMap_eq_none_iff.mpr (hsub hy)⟩

/-- **Arbitrary quotient equality.** Two literal subsets have the same image in `E upper S` iff
they agree outside `S` and either both meet `S` or neither does. -/
theorem image_eq_image_iff {S H₁ H₂ : Set E} :
    collapseMap S '' H₁ = collapseMap S '' H₂ ↔
      H₁ \ S = H₂ \ S ∧ ((H₁ ∩ S).Nonempty ↔ (H₂ ∩ S).Nonempty) := by
  have key : ∀ H : Set E, (none ∈ collapseMap S '' H ↔ (H ∩ S).Nonempty) := by
    intro H
    simp only [mem_image]
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨x, hx, collapseMap_eq_none_iff.mp h⟩
    · rintro ⟨x, hx, hS⟩; exact ⟨x, hx, collapseMap_eq_none_iff.mpr hS⟩
  have key2 : ∀ (H : Set E) (x : E) (hx : x ∉ S),
      (some ⟨x, hx⟩ ∈ collapseMap S '' H ↔ x ∈ H) := by
    intro H x hx
    simp only [mem_image]
    constructor
    · rintro ⟨y, hy, h⟩
      by_cases hyS : y ∈ S
      · rw [(collapseMap_eq_none_iff).mpr hyS] at h; exact absurd h (by simp)
      · rw [collapseMap_of_not_mem hyS] at h
        have := congrArg Subtype.val (Option.some.inj h)
        simp only at this; exact this ▸ hy
    · intro h; exact ⟨x, h, collapseMap_of_not_mem hx⟩
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext x
      simp only [mem_diff]
      constructor
      · rintro ⟨hx, hxS⟩
        exact ⟨(key2 H₂ x hxS).mp (h ▸ (key2 H₁ x hxS).mpr hx), hxS⟩
      · rintro ⟨hx, hxS⟩
        exact ⟨(key2 H₁ x hxS).mp (h.symm ▸ (key2 H₂ x hxS).mpr hx), hxS⟩
    · rw [← key H₁, ← key H₂, h]
  · rintro ⟨hdiff, hmeet⟩
    ext z
    rcases z with _ | ⟨x, hx⟩
    · rw [key H₁, key H₂]; exact hmeet
    · rw [key2 H₁ x hx, key2 H₂ x hx]
      constructor
      · intro h1
        have : x ∈ H₁ \ S := ⟨h1, hx⟩
        rw [hdiff] at this; exact this.1
      · intro h2
        have : x ∈ H₂ \ S := ⟨h2, hx⟩
        rw [← hdiff] at this; exact this.1

/-- The literal empty set does **not** map to the distinguished singleton: its image is empty.
Only a *formal* inverse system of nonempty subsets of `S` maps to `{⋆_S}` (see
`formalSystem_volume_le`). -/
theorem image_empty_ne_star (S : Set E) : collapseMap S '' (∅ : Set E) ≠ star S := by
  simp [star]

/-- **Quotient-to-bound principle (literal form).** If a literal subset `H` has image `{⋆_S}`,
then its measure is at most that of `S`. -/
theorem measure_le_of_image_eq_star [MeasurableSpace E] (μ : Measure E) {S H : Set E}
    (h : collapseMap S '' H = star S) : μ H ≤ μ S :=
  measure_mono (image_eq_star_iff.mp h).2

/-- **Quotient-to-bound principle (formal inverse system form).** A formal inverse system
`F : ι → Set E` whose members all map to `{⋆_S}` (so each is a nonempty subset of `S`) has
inverse-limit volume `⨅ i, μ (F i)` at most `μ S`. This holds even when `⋂ i, F i = ∅`, the
"formal empty set" of Remark 3.9.5(v). -/
theorem formalSystem_volume_le [MeasurableSpace E] (μ : Measure E) {ι : Type*} [Nonempty ι]
    {S : Set E} (F : ι → Set E) (hF : ∀ i, collapseMap S '' F i = star S) :
    ⨅ i, μ (F i) ≤ μ S :=
  (iInf_le _ (Classical.arbitrary ι)).trans (measure_le_of_image_eq_star μ (hF _))

/-- **Arbitrary quotient equality gives no volume bound.** Take `E = Fin 3` with counting
measure and `S = {0, 1}`. Then `H₁ = univ` and `H₂ = {0, 2}` have equal images in
`E upper S`, but `μ H₁ = 3 > 2 = μ H₂`. -/
theorem image_eq_image_not_bound :
    ∃ (S H₁ H₂ : Set (Fin 3)), collapseMap S '' H₁ = collapseMap S '' H₂ ∧
      (Measure.count H₂ : ENNReal) < Measure.count H₁ := by
  refine ⟨{0, 1}, univ, {0, 2}, ?_, ?_⟩
  · rw [image_eq_image_iff]
    refine ⟨?_, ?_⟩
    · ext x; fin_cases x <;> simp
    · exact ⟨fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  · rw [Measure.count_apply_finite _ (toFinite _), Measure.count_apply_finite _ (toFinite _)]
    norm_num [Set.Finite.toFinset, Set.toFinset_insert]
    decide

end Collapse

section IsmMeasure

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [IsTopologicalAddGroup V] [LocallyCompactSpace V]

/-- **Lattice-preserving automorphisms have Haar modulus one.** Suppose a topological additive
automorphism `g` of a locally compact group `V` satisfies `g ⁻¹' Λ = Λ` for a nonempty
compact open `Λ`. In Ism, `V` is the space of `H`-invariants of `O^{×μ}(G)` (made into a
`ℚ_p`-vector space) and `Λ` is the lattice cut out by the image of `O^×(G)^H`. Then `g`
scales Haar measure by `1`. -/
theorem addEquivAddHaarChar_eq_one_of_preserves (g : V ≃ₜ+ V) {Λ : Set V}
    (hΛc : IsCompact Λ) (hΛo : IsOpen Λ) (hΛn : Λ.Nonempty) (hg : g ⁻¹' Λ = Λ) :
    addEquivAddHaarChar g = 1 := by
  set μ : Measure V := Measure.addHaar
  have h0 : μ Λ ≠ 0 := (hΛo.measure_pos μ hΛn).ne'
  have htop : μ Λ ≠ ⊤ := hΛc.measure_lt_top.ne
  have h := addEquivAddHaarChar_smul_preimage μ (X := Λ) g
  rw [hg] at h
  have h' : ((addEquivAddHaarChar g : ENNReal)) * μ Λ = 1 * μ Λ := by
    rw [one_mul]; simpa [ENNReal.smul_def] using h
  have := (ENNReal.mul_left_inj h0 htop).mp h'
  exact_mod_cast this

/-- **Ism-type automorphisms preserve log-volume.** Under the hypotheses of
`addEquivAddHaarChar_eq_one_of_preserves`, `μ (g '' X) = μ X` for every Haar measure `μ` and
every set `X`. -/
theorem measure_image_eq_of_preserves (μ : Measure V) [μ.IsAddHaarMeasure] [μ.Regular]
    (g : V ≃ₜ+ V) {Λ : Set V} (hΛc : IsCompact Λ) (hΛo : IsOpen Λ) (hΛn : Λ.Nonempty)
    (hg : g ⁻¹' Λ = Λ) (X : Set V) : μ (g '' X) = μ X := by
  have hg' : g.symm ⁻¹' Λ = Λ := by
    ext x
    constructor
    · intro hx
      have : g (g.symm x) ∈ Λ := by
        have h1 : g.symm x ∈ g ⁻¹' Λ := by rw [hg]; exact hx
        exact h1
      simpa using this
    · intro hx
      have : g.symm x ∈ g ⁻¹' Λ := by simpa using hx
      rwa [hg] at this
  have h1 := addEquivAddHaarChar_eq_one_of_preserves g.symm hΛc hΛo hΛn hg'
  have h := addEquivAddHaarChar_smul_preimage μ (X := X) g.symm
  rw [h1, one_smul] at h
  rw [← h]
  congr 1
  ext x; simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hx; exact ⟨g.symm x, hx, by simp⟩

omit [BorelSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] in
/-- **Orbit hulls are controlled from above, not below.** If every member of a family `Γ` of
automorphisms stabilizes `W` and `R ⊆ W`, then the union of the `Γ`-translates of `R` has
measure at most `μ W`. The lattice clause of Ism gives upper control of this kind on orbit
unions. Without further input it gives no lower bound on the hull volume `B`. -/
theorem measure_orbit_union_le (μ : Measure V) (Γ : Set (V ≃ₜ+ V)) {R W : Set V}
    (hW : ∀ g ∈ Γ, g '' W = W) (hR : R ⊆ W) :
    μ (⋃ g ∈ Γ, g '' R) ≤ μ W := by
  refine measure_mono (iUnion₂_subset fun g hg => ?_)
  rw [← hW g hg]; exact image_mono hR

end IsmMeasure

end IndeterminacyQuotientCriticalComparison
