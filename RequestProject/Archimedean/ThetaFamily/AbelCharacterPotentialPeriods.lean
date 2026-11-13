module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterKernelConstants
public import RequestProject.Archimedean.ThetaFamily.AbelCharacterRecovery

/-! The already constructed real Čech potentials have exactly the prescribed
real periods. This fixes the integral-character normalization before the later
exponential and oriented Serre comparisons; neither comparison is assumed here. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ
local instance abelPotentialPeriodsTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- A finite sum of increments of the actual real scalar potentials. -/
def abelCharacterPotentialLoopSum
    (D : AbelSmoothDiskCover C σ hSmooth) (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) (γ : Path p p)
    {n : ℕ} (t : ℕ → Set.Icc (0 : ℝ) 1) (d : Fin n → ↥D.disks)
    (hm : Monotone t)
    (hd : ∀ j : Fin n, MapsTo γ (Icc (t j.val) (t (j.val + 1)))
      ((d j).val.outer.domain C σ hSmooth)) : ℝ :=
  ∑ j : Fin n,
    (abelCharacterRealPotential C σ hSmooth D p χ (d j)
      ⟨γ (t (j.val + 1)), hd j ⟨hm (Nat.le_succ _), le_rfl⟩⟩ -
     abelCharacterRealPotential C σ hSmooth D p χ (d j)
      ⟨γ (t j.val), hd j ⟨le_rfl, hm (Nat.le_succ _)⟩⟩)

/-- The literal potential increments recover the character on the literal
based-loop integral, including repeated subdivision times. -/
theorem abelCharacterPotentialLoopSum_eq
    (D : AbelSmoothDiskCover C σ hSmooth) (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) (γ : Path p p)
    {n : ℕ} (t : ℕ → Set.Icc (0 : ℝ) 1) (d : Fin n → ↥D.disks)
    (h0 : t 0 = 0) (hn : t n = 1) (hm : Monotone t)
    (hd : ∀ j : Fin n, MapsTo γ (Icc (t j.val) (t (j.val + 1)))
      ((d j).val.outer.domain C σ hSmooth)) :
    abelCharacterPotentialLoopSum C σ hSmooth D p χ γ t d hm hd =
      χ ⟨abelPathIntegral C σ hSmooth γ,
        (mem_abelIntegralPeriods_iff C σ hSmooth p _).mpr ⟨γ, rfl⟩⟩ := by
  classical
  let S : AbelPathSubdivision C σ hSmooth γ := {
    time := t
    length := n
    first := h0
    last := hn
    monotone := hm
    disk := fun j => (d j).val.outer
    subordinate := hd }
  let L := abelIntegralPeriods C σ hSmooth p
  let e (q : ComplexRationalPoint C σ) : ↥D.disks :=
    ⟨Classical.choose (D.inner_cover q), (Classical.choose_spec (D.inner_cover q)).1⟩
  have he (q : ComplexRationalPoint C σ) : q ∈ (e q).val.outer.domain C σ hSmooth :=
    (e q).val.core_subset_outer C σ hSmooth
      ((e q).val.inner_subset_core C σ hSmooth (Classical.choose_spec (D.inner_cover q)).2)
  let g (q : ComplexRationalPoint C σ) : V :=
    anchoredLocalAbelLift C σ hSmooth p (e q).val.outer ⟨q, he q⟩
  have hx (j : Fin n) : γ (t j.val) ∈ (d j).val.outer.domain C σ hSmooth :=
    hd j ⟨le_rfl, hm (Nat.le_succ _)⟩
  have hy (j : Fin n) : γ (t (j.val + 1)) ∈ (d j).val.outer.domain C σ hSmooth :=
    hd j ⟨hm (Nat.le_succ _), le_rfl⟩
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
  have hv : (∑ j : Fin n, (a j - b j)) =
      (⟨abelPathIntegral C σ hSmooth γ,
        (mem_abelIntegralPeriods_iff C σ hSmooth p _).mpr ⟨γ, rfl⟩⟩ : L) := by
    exact Subtype.ext hloop.symm
  let f (k : ℕ) : ℝ := abelCharacterRealPotential C σ hSmooth D p χ
    (e (γ (t k))) ⟨γ (t k), he _⟩
  let v (j : Fin n) : ℝ :=
    abelCharacterRealPotential C σ hSmooth D p χ (d j)
      ⟨γ (t (j.val + 1)), hy j⟩ -
    abelCharacterRealPotential C σ hSmooth D p χ (d j) ⟨γ (t j.val), hx j⟩
  have hχ (j : Fin n) : χ (a j - b j) = v j - (f (j.val + 1) - f j.val) := by
    rw [map_sub]
    have ha := abelCharacterRealPotential_coboundary C σ hSmooth D p χ
      (d j) (e (γ (t j.val))) ⟨γ (t j.val), hx j, he _⟩
    have hb := abelCharacterRealPotential_coboundary C σ hSmooth D p χ
      (d j) (e (γ (t (j.val + 1)))) ⟨γ (t (j.val + 1)), hy j, he _⟩
    change χ (a j) = _ at ha
    change χ (b j) = _ at hb
    rw [ha, hb]
    dsimp only [f, v]
    abel
  have hf : (∑ j : Fin n, (f (j.val + 1) - f j.val)) = 0 := by
    calc
      _ = ∑ j ∈ Finset.range n, (f (j + 1) - f j) :=
        Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j) n
      _ = f n - f 0 := Finset.sum_range_sub f n
      _ = 0 := by
        have hends : γ (t n) = γ (t 0) := by simp only [h0, hn, γ.source, γ.target]
        have hfends : f n = f 0 := congrArg (fun q =>
          abelCharacterRealPotential C σ hSmooth D p χ (e q) ⟨q, he q⟩) hends
        rw [hfends, sub_self]
  symm
  rw [← hv, map_sum]
  calc
    _ = ∑ j : Fin n, (v j - (f (j.val + 1) - f j.val)) :=
      Finset.sum_congr rfl (fun j _ => hχ j)
    _ = ∑ j : Fin n, v j := by rw [Finset.sum_sub_distrib, hf, sub_zero]
    _ = _ := rfl

/-- An integer-valued actual period character gives exactly an integer value,
without an exponential or Serre normalization being inserted into the sum. -/
theorem abelCharacterPotentialLoopSum_integer
    (D : AbelSmoothDiskCover C σ hSmooth) (p : ComplexRationalPoint C σ)
    (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℤ) (γ : Path p p)
    {n : ℕ} (t : ℕ → Set.Icc (0 : ℝ) 1) (d : Fin n → ↥D.disks)
    (h0 : t 0 = 0) (hn : t n = 1) (hm : Monotone t)
    (hd : ∀ j : Fin n, MapsTo γ (Icc (t j.val) (t (j.val + 1)))
      ((d j).val.outer.domain C σ hSmooth)) :
    abelCharacterPotentialLoopSum C σ hSmooth D p
      ((Int.castAddHom ℝ).toIntLinearMap.comp χ) γ t d hm hd =
        (χ ⟨abelPathIntegral C σ hSmooth γ,
          (mem_abelIntegralPeriods_iff C σ hSmooth p _).mpr ⟨γ, rfl⟩⟩ : ℝ) :=
  abelCharacterPotentialLoopSum_eq C σ hSmooth D p _ γ t d h0 hn hm hd

end ArithCoh.Archimedean.ThetaFamily
