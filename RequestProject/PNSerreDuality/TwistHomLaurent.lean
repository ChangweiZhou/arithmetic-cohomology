module

public import RequestProject.PNSerreDuality.CechTracePairing
public import RequestProject.PNSerreDuality.LaurentTotal

/-!
# Every `O`-linear map between twisting sheaves is multiplication by a polynomial

Let `f : O(a) ⟶ O(b)` be an arbitrary morphism of `O`-modules on `ℙᴺ_R` (no hypothesis). On the
chart `D₊(X_i)` it is multiplication by the chart quotient `q_i = f(X_i^a) / X_i^a`, a section of
`O(b - a)` (`twistHom_eq_mul`). The chart quotients agree on overlaps (uniqueness of the
multiplier against the chart frame), so their Laurent expansions coincide. Hence there is one
Laurent polynomial `σ` with

`Λ_b (f t) = σ · Λ_a t` on every standard intersection (`twistHom_laurent`),

and, for `N ≥ 1`, `σ` is a homogeneous polynomial of degree `b - a` (`twistHom_poly`). On actual
Čech cochains, `f` is `mulCochain σ` in Laurent coordinates (`ΛC_twistHom`).
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Opposite Finset ArithCoh.Geom
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-- Morphisms of sheaves of modules commute with restriction of sections. -/
lemma modules_app_res {M M' : (space R N).Modules} (f : M ⟶ M') {U V : (space R N).Opens}
    (h : V ≤ U) (x : Γ(M, U)) :
    f.app V (M.presheaf.map (homOfLE h).op x) = M'.presheaf.map (homOfLE h).op (f.app U x) := by
  have := f.mapPresheaf.naturality (homOfLE h).op
  exact congrArg (fun g => g.hom x) this

section

variable {a b : ℤ} (f : PNTwist R N a ⟶ PNTwist R N b)

/-- The frame `X_i^a` of `O(a)` on `D₊(X_i)`. -/
def chartFrame (n : ℤ) (i : Fin (N + 1)) : Γ(PNTwist R N n, stdOpen R N i) :=
  (twistCoord n i le_rfl).symm 1

/-- The chart quotient `f(X_i^a) / X_i^a`, a section of `O(b - a)` on `D₊(X_i)`. -/
def chartQuot (i : Fin (N + 1)) : Γ(PNTwist R N (b - a), stdOpen R N i) :=
  (twistCoord (b - a) i le_rfl).symm
    (twistCoord b i le_rfl (f.app (stdOpen R N i) (chartFrame a i)))

lemma twistCoord_chartFrame_res (n : ℤ) (i : Fin (N + 1)) {W : (space R N).Opens}
    (hW : W ≤ stdOpen R N i) : twistCoord n i hW (twistRes n hW (chartFrame n i)) = 1 := by
  have := twistCoord_res n i (le_refl (stdOpen R N i)) hW (chartFrame n i)
  rw [show hW.trans (le_refl _) = hW from rfl] at this
  rw [this, chartFrame, LinearEquiv.apply_symm_apply, map_one]

/-- **On a chart, `f` is multiplication by its chart quotient.** -/
theorem twistHom_eq_mul (i : Fin (N + 1)) {W : (space R N).Opens} (hW : W ≤ stdOpen R N i)
    (t : Γ(PNTwist R N a, W)) :
    f.app W t = PNTwist_mul R N (show (b - a) + a = b by ring) W
      (twistRes (b - a) hW (chartQuot f i)) t := by
  set c := twistCoord a i hW t with hc
  have ht : t = c • twistRes a hW (chartFrame a i) := by
    apply (twistCoord a i hW).injective
    rw [map_smul, twistCoord_chartFrame_res, smul_eq_mul, mul_one]
  apply (twistCoord b i hW).injective
  rw [twistChartSections_mul]
  conv_lhs => rw [ht]
  rw [Scheme.Modules.Hom.app_smul]
  change twistCoord b i hW (c • f.app W
      ((PNTwist R N a).presheaf.map (homOfLE hW).op (chartFrame a i))) = _
  rw [modules_app_res, map_smul, smul_eq_mul]
  have h1 := twistCoord_res b i (le_refl (stdOpen R N i)) hW
    (f.app (stdOpen R N i) (chartFrame a i))
  have h2 := twistCoord_res (b - a) i (le_refl (stdOpen R N i)) hW (chartQuot f i)
  change twistCoord b i hW (twistRes b hW (f.app (stdOpen R N i) (chartFrame a i))) =
    resO hW (twistCoord b i le_rfl (f.app (stdOpen R N i) (chartFrame a i))) at h1
  change twistCoord (b - a) i hW (twistRes (b - a) hW (chartQuot f i)) =
    resO hW (twistCoord (b - a) i le_rfl (chartQuot f i)) at h2
  change c * twistCoord b i hW (twistRes b hW (f.app (stdOpen R N i) (chartFrame a i))) =
    twistCoord (b - a) i hW (twistRes (b - a) hW (chartQuot f i)) * twistCoord a i hW t
  rw [h1, h2, chartQuot, LinearEquiv.apply_symm_apply, ← hc, mul_comm]

/-- The chart quotients of two charts agree on the overlap. -/
theorem chartQuot_overlap (i j : Fin (N + 1)) {W : (space R N).Opens}
    (hi : W ≤ stdOpen R N i) (hj : W ≤ stdOpen R N j) :
    twistRes (b - a) hi (chartQuot f i) = twistRes (b - a) hj (chartQuot f j) := by
  have hmul := (twistHom_eq_mul f i hi (twistRes a hi (chartFrame a i))).symm.trans
    (twistHom_eq_mul f j hj (twistRes a hi (chartFrame a i)))
  have := congrArg (twistCoord b i hi) hmul
  rw [twistChartSections_mul, twistChartSections_mul, twistCoord_chartFrame_res, mul_one,
    mul_one] at this
  exact (twistCoord (b - a) i hi).injective this

/-- The Laurent expansion of the chart quotient of chart `i`. -/
def chartSigma (i : Fin (N + 1)) : L (Fin (N + 1)) R :=
  Λ (b - a) (singleton_nonempty i)
    (twistRes (b - a) (Finset.inf_le (mem_singleton_self i)) (chartQuot f i))

lemma Λ_chartQuot {I : Finset (Fin (N + 1))} (hI : I.Nonempty) {i : Fin (N + 1)} (hi : i ∈ I) :
    Λ (b - a) hI (twistRes (b - a) (Finset.inf_le hi) (chartQuot f i)) = chartSigma f i := by
  unfold chartSigma
  rw [← Λ_res (b - a) (singleton_nonempty i) hI (singleton_subset_iff.2 hi)
    ((pnSys R N).anti (singleton_subset_iff.2 hi)), twistRes_twistRes]

lemma chartSigma_eq (i j : Fin (N + 1)) : chartSigma f i = chartSigma f j := by
  have hI : ({i, j} : Finset (Fin (N + 1))).Nonempty := insert_nonempty _ _
  have hi : i ∈ ({i, j} : Finset (Fin (N + 1))) := mem_insert_self _ _
  have hj : j ∈ ({i, j} : Finset (Fin (N + 1))) := mem_insert_of_mem (mem_singleton_self _)
  rw [← Λ_chartQuot f hI hi, ← Λ_chartQuot f hI hj, chartQuot_overlap]

/-- **Laurent expansion of an arbitrary twist morphism**, chart by chart. -/
theorem Λ_twistHom {I : Finset (Fin (N + 1))} (hI : I.Nonempty) (t : Γ(PNTwist R N a, stdInter R N I))
    (i : Fin (N + 1)) :
    Λ b hI (f.app (stdInter R N I) t) =
      toLaurentAlg (chartSigma f i) * toLaurentAlg (Λ a hI t) := by
  obtain ⟨i', hi'⟩ := hI
  rw [twistHom_eq_mul f i' (Finset.inf_le hi'), laurent_mul, Λ_chartQuot f _ hi', chartSigma_eq f i' i]
  rfl

/-- The chart Laurent sums are admissible on every singleton. -/
lemma chartSigma_adm (i : Fin (N + 1)) : Adm (b - a) {i} (chartSigma f i) :=
  (mem_range_Λ_iff (b - a) (singleton_nonempty i) _).1 ⟨_, rfl⟩

/-- **For `N ≥ 1` the multiplier is a homogeneous polynomial of degree `b - a`.** -/
theorem twistHom_poly (hN : 0 < N) :
    ∀ α ∈ (chartSigma f 0).support, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = b - a := by
  intro α hα
  obtain ⟨hs, h0⟩ := chartSigma_adm f 0 α hα
  have h1 := (chartSigma_adm f ⟨1, by omega⟩ α (by rwa [chartSigma_eq f ⟨1, by omega⟩ 0])).2
  refine ⟨fun i => ?_, hs⟩
  by_contra hneg
  have hi := mem_neg.2 (not_le.1 hneg)
  have e0 := mem_singleton.1 (h0 hi)
  have e1 := mem_singleton.1 (h1 hi)
  rw [e0] at e1
  exact absurd (congrArg Fin.val e1) (by simp)

/-- **On actual Čech cochains a twist morphism is multiplication by its polynomial.** -/
theorem ΛC_twistHom (c : (pnS R N a).Cochain) :
    ΛC b (mapCochain ((SheafOfModules.toSheaf _).map f) (pnSys R N) c) =
      mulCochain (chartSigma f 0) (ΛC a c) := by
  funext I
  by_cases hI : I.Nonempty
  · rw [ΛC_pos _ _ hI]
    change Λ b hI (f.app (stdInter R N I) (c I)) =
      toLaurentAlg (chartSigma f 0) * toLaurentAlg (ΛC a c I)
    rw [Λ_twistHom f hI (c I) 0, ΛC_pos _ _ hI]
  · rw [ΛC, dif_neg hI]
    change (0 : L (Fin (N + 1)) R) = toLaurentAlg (chartSigma f 0) * toLaurentAlg (ΛC a c I)
    rw [ΛC, dif_neg hI, toLaurentAlg_zero, mul_zero]

end

end ArithCoh.PNSerre
