import RequestProject.Deligne.FRR.ZChartSectionsOn
import RequestProject.Deligne.FRR.ZClearVertical
import RequestProject.Deligne.FRR.ZTensorSpan

/-! # Row Z15 `hdual` (R4)(G1): chart sections of `O(D)` by orders (worker wF1)

`X` integral, `V` a cover (all `Vᵢ ∋ η`), `φ` local equations, `ord` orders at a family `pt : P → X` of points
(FRR: the codimension-one points, `actualRRFiniteOrdDivisor`), with the facts FRR proves for its regular surface as
hypotheses: `ord_y a ≥ 0 ↔ a ∈ O_{X,y}` (`hmem`), `ord_y ≥ 0` at all `y ⤳ x` ⇒ `a ∈ O_{X,x}` (`hnormal`, FRR's
`frrZ_mem_stalk_of_ord_nonneg`), `ord_y φᵢ = D y` on `Vᵢ` (`hφ`, FRR's `frrZ_ordAt_phi`).
* **`frrZ_mem_ratOn_iff_ord`**: for `f ≠ 0`, `f ∈ L_W(φ) ↔ ∀ y ∈ W, 0 ≤ D y + ord_y f` (any open `W ∋ η`);
* `frrZConstUnitR`, `frrZConstMonoidR` (nonzero constants of `R`), `frrZRatOnR` (`L_W(φ)` as `R`-module);
* **`frrZ_mem_span_ratOn_iff_ord`**: for `f ≠ 0`, `f ∈ K·L_W(φ) ↔ ∀ y horizontal in W, 0 ≤ D y + ord_y f`
  (constants effective, order `0` at horizontal and `≥ 1` somewhere at each vertical prime; `frrZ_clear_vertical`
  applied to `D + div f` restricted to `W`). With `W = Vᵢ` this is the chart description `(G1)` of `Iᵢ(d)`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.Deligne.FRR
variable {X : Scheme.{0}} [IsIntegral X] {ι : Type} (V : ι → X.Opens) (hV : ∀ i, genericPoint X ∈ V i)
  (hcov : ∀ x : X, ∃ i, x ∈ V i)
  {P : Type} (pt : P → X) (ord : P → X.functionFieldˣ → ℤ)
  (hmul : ∀ y a b, ord y (a * b) = ord y a + ord y b)
  (hmem : ∀ y a, 0 ≤ ord y a ↔ ∃ r : X.presheaf.stalk (pt y), algebraMap _ X.functionField r = a)
  (hnormal : ∀ (x : X) (a : X.functionFieldˣ), (∀ y, pt y ⤳ x → 0 ≤ ord y a) →
    ∃ r : X.presheaf.stalk x, algebraMap _ X.functionField r = a)
  (d : P → ℤ) (φ : ι → X.functionFieldˣ) (hφ : ∀ y i, pt y ∈ V i → ord y (φ i) = d y)

include hcov hmul hmem hnormal hφ in
/-- **(G1), integral form**: for `f ≠ 0`, `f ∈ L_W(φ) ↔ D + div f ≥ 0` at the codimension-one points of `W`. -/
theorem frrZ_mem_ratOn_iff_ord {W : X.Opens} (hW : genericPoint X ∈ W) (f : X.functionFieldˣ) :
    (f : X.functionField) ∈ frrZRatOn V hV W hW φ ↔ ∀ y, pt y ∈ W → 0 ≤ d y + ord y f := by
  constructor
  · intro hf y hy
    obtain ⟨i, hi⟩ := hcov (pt y)
    obtain ⟨t, ht⟩ := hf i
    have h := (hmem y (f * φ i)).mpr ⟨_, ((frrZ_germ_eq_stalk (U := W ⊓ V i) ⟨hW, hV i⟩ ⟨hy, hi⟩ t).symm.trans ht).trans
      (Units.val_mul _ _).symm⟩
    rw [hmul, hφ y i hi] at h
    linarith
  · intro h i
    obtain ⟨t, ht⟩ := frrZ_exists_section_of_stalks (U := W ⊓ V i) ⟨hW, hV i⟩ ((f * φ i : X.functionFieldˣ) : X.functionField)
      fun x hx => hnormal x (f * φ i) fun y hyx => by
        have hy : pt y ∈ W ⊓ V i := hyx.mem_open (W ⊓ V i).isOpen hx
        rw [hmul, hφ y i hy.2]
        linarith [h y hy.1]
    exact ⟨t, ht.trans (Units.val_mul _ _)⟩

section Span
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra R X.functionField] [Algebra K X.functionField] [IsScalarTower R K X.functionField]
  (φb : R →+* Γ(X, ⊤)) (hR : ∀ r, algebraMap R X.functionField r = frrZGerm ⊤ trivial (φb r))

/-- The nonzero constant `r` as a unit of `K(X)`. -/
def frrZConstUnitR {r : R} (hr : r ≠ 0) : X.functionFieldˣ :=
  Units.mk0 (algebraMap R X.functionField r) (frrZ_algebraMap_ne_zero (K := K) hr)

/-- The nonzero constants as a submonoid of `K(X)ˣ`. -/
def frrZConstMonoidR : Submonoid X.functionFieldˣ where
  carrier := {u | ∃ (r : R) (hr : r ≠ 0), u = frrZConstUnitR (K := K) hr}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, Units.ext (by simp [frrZConstUnitR])⟩
  one_mem' := ⟨1, one_ne_zero, Units.ext (by simp [frrZConstUnitR])⟩

/-- `L_W(φ)` as an `R`-submodule of `K(X)` (constants are global sections). -/
def frrZRatOnR {W : X.Opens} (hW : genericPoint X ∈ W) (φ : ι → X.functionFieldˣ) :
    Submodule R X.functionField :=
  { (frrZRatOn V hV W hW φ).toAddSubmonoid with
    smul_mem' := fun r f hf => by
      change r • f ∈ frrZRatOn V hV W hW φ
      rw [Algebra.smul_def, hR, ← frrZGerm_res le_top hW]
      exact frrZRatOn_germ_mul V hV hW φ _ hf }

variable (div : X.functionFieldˣ → P →₀ ℤ) (hdmul : ∀ a b, div (a * b) = div a + div b)
  (hdmem : ∀ y a, 0 ≤ div a y ↔ ∃ r : X.presheaf.stalk (pt y), algebraMap _ X.functionField r = a)
  (hdnormal : ∀ (x : X) (a : X.functionFieldˣ), (∀ y, pt y ⤳ x → 0 ≤ div a y) →
    ∃ r : X.presheaf.stalk x, algebraMap _ X.functionField r = a)
  (D : P →₀ ℤ) (hDφ : ∀ y i, pt y ∈ V i → div (φ i) y = D y) (H : P → Prop)
  (hc0 : ∀ (r : R) (hr : r ≠ 0), 0 ≤ div (frrZConstUnitR (K := K) hr))
  (hch : ∀ (r : R) (hr : r ≠ 0) y, H y → div (frrZConstUnitR (K := K) hr) y = 0)
  (hcv : ∀ y, ¬ H y → ∃ (r : R) (hr : r ≠ 0), 1 ≤ div (frrZConstUnitR (K := K) hr) y)

include hcov hR hdmul hdmem hdnormal hDφ hc0 hch hcv in
/-- **(G1)**: for `f ≠ 0`, `f ∈ K·L_W(φ) ↔ D + div f ≥ 0` at the `H`-points (horizontal primes) of `W`. -/
theorem frrZ_mem_span_ratOn_iff_ord {W : X.Opens} (hW : genericPoint X ∈ W) (f : X.functionFieldˣ) :
    (f : X.functionField) ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set X.functionField) ↔
      ∀ y, H y → pt y ∈ W → 0 ≤ D y + div f y := by
  have hint := frrZ_mem_ratOn_iff_ord V hV hcov pt (fun y a => div a y)
    (fun y a b => by simp only [hdmul, Finsupp.add_apply]) hdmem hdnormal D φ hDφ hW
  have hsm : ∀ (r : R) (hr : r ≠ 0), r • (f : X.functionField) =
      ((frrZConstUnitR (K := K) hr * f : X.functionFieldˣ) : X.functionField) := fun r hr => by
    rw [Algebra.smul_def, Units.val_mul]; rfl
  change _ ∈ Submodule.span K (frrZRatOnR V hV φb hR hW φ : Set X.functionField) ↔ _
  rw [frrZ_mem_span_iff]
  constructor
  · rintro ⟨r, hr, hrf⟩ y hy hyW
    rw [hsm r hr] at hrf
    have := (hint _).mp hrf y hyW
    rw [hdmul, Finsupp.add_apply, hch r hr y hy, zero_add] at this
    exact this
  · intro h
    have hone : div 1 = 0 := by
      have := hdmul 1 1; rw [mul_one] at this
      exact left_eq_add.mp this
    classical
    obtain ⟨t, ⟨r, hr, rfl⟩, ht⟩ := frrZ_clear_vertical div hdmul hone (frrZConstMonoidR (K := K))
      (by rintro _ ⟨r, hr, rfl⟩; exact hc0 r hr) H
      (fun y hy => by obtain ⟨r, hr, h1⟩ := hcv y hy; exact ⟨_, ⟨r, hr, rfl⟩, h1⟩)
      ((D + div f).filter fun y => pt y ∈ W)
      (fun y hy => by
        rw [Finsupp.filter_apply]
        split_ifs with hyW
        · exact h y hy hyW
        · exact le_rfl)
    refine ⟨r, hr, ?_⟩
    change r • (f : X.functionField) ∈ frrZRatOn V hV W hW φ
    rw [hsm r hr]
    refine (hint _).mpr fun y hyW => ?_
    have := ht y
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply,
      if_pos hyW] at this
    rw [hdmul, Finsupp.add_apply]
    linarith

end Span


end ArithCoh.Deligne.FRR
