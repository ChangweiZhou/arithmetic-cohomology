module

public import RequestProject.Archimedean.ThetaFamily.AbelSmoothDiskCover
public import RequestProject.Archimedean.ThetaFamily.AbelPeriodFiniteGeneration

/-!
# Recovery of a character from the actual period-valued overlap cocycle

If a real character of the actual integer-period module sends the actual
overlap transitions to differences of disk constants, it is zero. An actual
finite-cover subdivision expresses every loop integral as a sum of genuine
transition periods; the character values then telescope. No character is
extended to the ambient vector space or assumed continuous.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ

local instance abelCharacterRecoveryPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- A constant coboundary for the actual period cocycle annihilates every actual
loop period. The constants will later be obtained from zero-class residuals. -/
theorem abelCharacter_eq_zero_of_transition_coboundary
    (D : AbelSmoothDiskCover C σ hSmooth) (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (c : ↥D.disks → ℝ)
    (hc : ∀ (i j : ↥D.disks)
      (q : ↥(i.val.outer.domain C σ hSmooth ∩ j.val.outer.domain C σ hSmooth)),
      χ (abelPeriodTransition C σ hSmooth p i.val.outer j.val.outer q) = c j - c i) :
    χ = 0 := by
  classical
  apply LinearMap.ext
  intro v
  change χ v = 0
  obtain ⟨γ, hγ⟩ := (mem_abelIntegralPeriods_iff C σ hSmooth p v.val).mp v.property
  obtain ⟨t, n, d, h0, hn, hm, hd⟩ :=
    exists_abelFiniteCoverPathSubdivision C σ hSmooth D.disks D.inner_cover γ
  let S : AbelPathSubdivision C σ hSmooth γ := {
    time := t
    length := n
    first := h0
    last := hn
    monotone := hm
    disk := fun j => (d j).val.outer
    subordinate := fun j u hu => (d j).val.core_subset_outer C σ hSmooth
      ((d j).val.inner_subset_core C σ hSmooth (hd j hu)) }
  let L := abelIntegralPeriods C σ hSmooth p
  let e (q : ComplexRationalPoint C σ) : ↥D.disks :=
    ⟨Classical.choose (D.inner_cover q), (Classical.choose_spec (D.inner_cover q)).1⟩
  have he (q : ComplexRationalPoint C σ) : q ∈ (e q).val.outer.domain C σ hSmooth :=
    (e q).val.core_subset_outer C σ hSmooth
      ((e q).val.inner_subset_core C σ hSmooth (Classical.choose_spec (D.inner_cover q)).2)
  let g (q : ComplexRationalPoint C σ) : V :=
    anchoredLocalAbelLift C σ hSmooth p (e q).val.outer ⟨q, he q⟩
  have hx (j : Fin n) : γ (t j.val) ∈ (d j).val.outer.domain C σ hSmooth :=
    (d j).val.core_subset_outer C σ hSmooth
      ((d j).val.inner_subset_core C σ hSmooth (hd j ⟨le_rfl, hm (Nat.le_succ _)⟩))
  have hy (j : Fin n) : γ (t (j.val + 1)) ∈ (d j).val.outer.domain C σ hSmooth :=
    (d j).val.core_subset_outer C σ hSmooth
      ((d j).val.inner_subset_core C σ hSmooth (hd j ⟨hm (Nat.le_succ _), le_rfl⟩))
  let a (j : Fin n) : L := abelPeriodTransition C σ hSmooth p
    (d j).val.outer (e (γ (t j.val))).val.outer ⟨γ (t j.val), hx j, he _⟩
  let b (j : Fin n) : L := abelPeriodTransition C σ hSmooth p
    (d j).val.outer (e (γ (t (j.val + 1)))).val.outer
      ⟨γ (t (j.val + 1)), hy j, he _⟩
  have hs (j : Fin n) : S.segmentIncrement j =
      (g (γ (t (j.val + 1))) - g (γ (t j.val))) + L.subtype (a j - b j) := by
    have hi := anchoredLocalAbelLift_increment C σ hSmooth p (d j).val.outer
      ⟨γ (t j.val), hx j⟩ ⟨γ (t (j.val + 1)), hy j⟩
      (γ.subpath (t j.val) (t (j.val + 1))) (S.subpath_range j)
    have hi' : anchoredLocalAbelLift C σ hSmooth p (d j).val.outer
        ⟨γ (t (j.val + 1)), hy j⟩ -
      anchoredLocalAbelLift C σ hSmooth p (d j).val.outer ⟨γ (t j.val), hx j⟩ =
        S.segmentIncrement j :=
      hi.trans (abelPathIntegral_eq_chartIncrement C σ hSmooth _ _ (S.subpath_range j))
    have ha : L.subtype (a j) = g (γ (t j.val)) -
        anchoredLocalAbelLift C σ hSmooth p (d j).val.outer ⟨γ (t j.val), hx j⟩ := rfl
    have hb : L.subtype (b j) = g (γ (t (j.val + 1))) -
        anchoredLocalAbelLift C σ hSmooth p (d j).val.outer
          ⟨γ (t (j.val + 1)), hy j⟩ := rfl
    rw [map_sub, ha, hb, ← hi']
    abel
  have hsumg : (∑ j : Fin n, (g (γ (t (j.val + 1))) - g (γ (t j.val)))) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range n, (g (γ (t (j + 1))) - g (γ (t j))) :=
        Fin.sum_univ_eq_sum_range (fun j => g (γ (t (j + 1))) - g (γ (t j))) n
      _ = g (γ (t n)) - g (γ (t 0)) := Finset.sum_range_sub (fun j => g (γ (t j))) n
      _ = 0 := by simp only [h0, hn, γ.source, γ.target, sub_self]
  have hloop : abelPathIntegral C σ hSmooth γ = L.subtype (∑ j : Fin n, (a j - b j)) := by
    rw [abelPathIntegral_eq_sum C σ hSmooth γ S, map_sum]
    change (∑ j : Fin n, S.segmentIncrement j) = _
    calc
      _ = (∑ j : Fin n, (g (γ (t (j.val + 1))) - g (γ (t j.val)))) +
          ∑ j : Fin n, L.subtype (a j - b j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hs j)
      _ = _ := by rw [hsumg, zero_add]
  have hv : (∑ j : Fin n, (a j - b j)) = v := by
    apply Subtype.ext
    exact hloop.symm.trans hγ
  let f (k : ℕ) : ℝ := -c (e (γ (t k)))
  have hχ (j : Fin n) : χ (a j - b j) = f (j.val + 1) - f j.val := by
    rw [map_sub]
    have ha : χ (a j) = c (e (γ (t j.val))) - c (d j) :=
      hc (d j) (e (γ (t j.val))) ⟨γ (t j.val), hx j, he _⟩
    have hb : χ (b j) = c (e (γ (t (j.val + 1)))) - c (d j) :=
      hc (d j) (e (γ (t (j.val + 1)))) ⟨γ (t (j.val + 1)), hy j, he _⟩
    rw [ha, hb]
    dsimp only [f]
    abel
  rw [← hv, map_sum]
  calc
    _ = ∑ j : Fin n, (f (j.val + 1) - f j.val) :=
      Finset.sum_congr rfl (fun j _ => hχ j)
    _ = ∑ j ∈ Finset.range n, (f (j + 1) - f j) :=
      Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j) n
    _ = f n - f 0 := Finset.sum_range_sub f n
    _ = 0 := by simp only [f, h0, hn, γ.source, γ.target, sub_self]

end ArithCoh.Archimedean.ThetaFamily
