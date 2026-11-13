module

public import RequestProject.PNSerreDuality.LaurentTotalLocal
public import RequestProject.PNSerreDuality.LaurentTotalDualityMain

/-!
# Finite windows for primal and dual total complexes

The upper-column quotient and the finite-interval subcomplex give actual comparison maps.
Their components are isomorphisms in the degrees where the finite Čech support lies inside
the chosen window. These comparisons use the full module dual in every degree.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-- Membership in a total term depends only on the slots in its degree window. -/
lemma totTerm_le_of_window (P : PolyData R N) {inc₁ inc₂ : ℤ → ℕ → Prop} (k : ℤ)
    (h : ∀ j ∈ Icc (k - N) k, ∀ l, inc₁ j l ↔ inc₂ j l) :
    totTerm P inc₁ k ≤ totTerm P inc₂ k := by
  intro x hx j l
  by_cases hj : j ∈ Icc (k - N) k
  · exact ⟨fun h₂ => (hx j l).1 ((h j hj l).2 h₂),
      fun h₂ => (hx j l).2 (fun h₁ => h₂ ((h j hj l).1 h₁))⟩
  · rw [totTerm_eq_zero_of_outside P hx j l hj]
    exact ⟨fun _ => zero_mem _, fun _ => rfl⟩

section Components

variable (P : PolyData R N) (vS hS : ℤ → ℤˣ) (hs : SignOK vS hS)
  {inc₁ inc₂ : ℤ → ℕ → Prop}

lemma totIncl_f_isIso_of_window (ok₁ : IncOK P inc₁) (ok₂ : IncOK P inc₂)
    (hsub : ∀ j l, inc₁ j l → inc₂ j l)
    (hno : ∀ j l l', inc₂ j l → ¬ inc₁ j l → l' < P.rank (j - 1) → ¬ inc₁ (j - 1) l')
    (k : ℤ) (hwin : ∀ j ∈ Icc (k - N) k, ∀ l, inc₂ j l → inc₁ j l) :
    IsIso ((totIncl R N P vS hS hs ok₁ ok₂ hsub hno).f k) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext h
  · intro y
    exact ⟨⟨y.1, totTerm_le_of_window P k
      (fun j hj l => ⟨hwin j hj l, hsub j l⟩) y.2⟩, rfl⟩

lemma totRes_f_isIso_of_window (ok₁ : IncOK P inc₁) (ok₂ : IncOK P inc₂)
    (hsub : ∀ j l, inc₂ j l → inc₁ j l)
    (hcl : ∀ j l l', inc₂ j l → inc₁ (j - 1) l' → inc₂ (j - 1) l')
    (k : ℤ) (hwin : ∀ j ∈ Icc (k - N) k, ∀ l, inc₁ j l → inc₂ j l) :
    IsIso ((totRes R N P vS hS hs ok₁ ok₂ hsub hcl).f k) := by
  have hm : totTerm P inc₁ k ≤ totTerm P inc₂ k :=
    totTerm_le_of_window P k (fun j hj l => ⟨hwin j hj l, hsub j l⟩)
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro x y hxy
    apply Subtype.ext
    have h := congrArg Subtype.val hxy
    change resLin R N inc₂ x.1 = resLin R N inc₂ y.1 at h
    rwa [resLin_of_mem P (hm x.2), resLin_of_mem P (hm y.2)] at h
  · intro y
    refine ⟨⟨y.1, totTerm_mono P hsub y.2⟩, ?_⟩
    exact Subtype.ext (resLin_of_mem P y.2)

end Components

variable (P : PolyData R N)

def allSlots : ℤ → ℕ → Prop := fun j l => l < P.rank j

def upperSlots (hi : ℤ) : ℤ → ℕ → Prop := fun j l => l < P.rank j ∧ j ≤ hi

lemma allSlots_ok : IncOK P (allSlots P) where
  rank _ _ h := h
  conv _ _ _ _ _ _ _ _ _ _ h := h

lemma upperSlots_ok (hi : ℤ) : IncOK P (upperSlots P hi) where
  rank _ _ h := h.1
  conv a b c l l' l'' hab hbc ha hc hb := ⟨hb, by have := hc.2; omega⟩

lemma upperSlots_sub (hi : ℤ) : ∀ j l, upperSlots P hi j l → allSlots P j l :=
  fun _ _ h => h.1

lemma upperSlots_closed (hi : ℤ) : ∀ j l l', upperSlots P hi j l →
    allSlots P (j - 1) l' → upperSlots P hi (j - 1) l' :=
  fun j l l' h h' => ⟨h', by have := h.2; omega⟩

lemma upperSlots_dual_closed (hi : ℤ) : ∀ j l l', allSlots P (-j) l →
    ¬ upperSlots P hi (-j) l → l' < P.dual.rank (j - 1) →
    ¬ upperSlots P hi (-(j - 1)) l' := by
  intro j l l' h hno _ h'
  apply hno
  exact ⟨h, by have := h'.2; omega⟩

/-- Primal projection onto all columns at or below `hi`. -/
def fullToUpperT (hi : ℤ) :
    (totT R N P (allSlots P) (allSlots_ok P)).complex ⟶
      (totT R N P (upperSlots P hi) (upperSlots_ok P hi)).complex :=
  totRes R N P (fun j => j.negOnePow) (fun _ => 1) signOK_T
    (allSlots_ok P) (upperSlots_ok P hi) (upperSlots_sub P hi) (upperSlots_closed P hi)

/-- The corresponding inclusion on the transposed dual total. -/
def upperToFullG (hi : ℤ) :
    (totG R N P (upperSlots P hi) (upperSlots_ok P hi)).complex ⟶
      (totG R N P (allSlots P) (allSlots_ok P)).complex :=
  totIncl R N P.dual (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow) signOK_G
    (upperSlots_ok P hi).dual (allSlots_ok P).dual
    (fun j l h => h.1) (upperSlots_dual_closed P hi)

lemma fullToUpperT_f_isIso (hi k : ℤ) (hk : k ≤ hi) : IsIso ((fullToUpperT P hi).f k) := by
  apply totRes_f_isIso_of_window
  intro j hj l hl
  exact ⟨hl, (mem_Icc.1 hj).2.trans hk⟩

lemma upperToFullG_f_isIso (hi k : ℤ) (hk : N - k ≤ hi) : IsIso ((upperToFullG P hi).f k) := by
  apply totIncl_f_isIso_of_window
  intro j hj l hl
  refine ⟨hl, ?_⟩
  have := (mem_Icc.1 hj).1
  omega

lemma finiteSlots_sub (lo hi : ℤ) : ∀ j l,
    incIv P lo hi (P.rank hi) j l → upperSlots P hi j l := by
  rintro j l ⟨hl, _, hj | ⟨hj, _⟩⟩ <;> exact ⟨hl, by omega⟩

lemma finiteSlots_closed (lo hi : ℤ) : ∀ j l l', upperSlots P hi j l →
    ¬ incIv P lo hi (P.rank hi) j l → l' < P.rank (j - 1) →
    ¬ incIv P lo hi (P.rank hi) (j - 1) l' := by
  rintro j l l' hj hno _ ⟨_, hlo, _⟩
  apply hno
  refine ⟨hj.1, by omega, ?_⟩
  rcases lt_or_eq_of_le hj.2 with h | rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl, hj.1⟩

lemma finiteSlots_dual_closed (lo hi : ℤ) : ∀ j l l',
    incIv P lo hi (P.rank hi) (-j) l → upperSlots P hi (-(j - 1)) l' →
    incIv P lo hi (P.rank hi) (-(j - 1)) l' := by
  rintro j l l' ⟨_, hlo, _⟩ hj
  refine ⟨hj.1, by omega, ?_⟩
  rcases lt_or_eq_of_le hj.2 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, h ▸ hj.1⟩

/-- The finite interval is a primal subcomplex of the upper-column quotient. -/
def finiteToUpperT (lo hi : ℤ) :
    (totT R N P (incIv P lo hi (P.rank hi)) (incIv_ok P lo hi (P.rank hi))).complex ⟶
      (totT R N P (upperSlots P hi) (upperSlots_ok P hi)).complex :=
  totIncl R N P (fun j => j.negOnePow) (fun _ => 1) signOK_T
    (incIv_ok P lo hi (P.rank hi)) (upperSlots_ok P hi)
    (finiteSlots_sub P lo hi) (finiteSlots_closed P lo hi)

/-- The corresponding projection on the transposed dual total. -/
def upperToFiniteG (lo hi : ℤ) :
    (totG R N P (upperSlots P hi) (upperSlots_ok P hi)).complex ⟶
      (totG R N P (incIv P lo hi (P.rank hi)) (incIv_ok P lo hi (P.rank hi))).complex :=
  totRes R N P.dual (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow) signOK_G
    (upperSlots_ok P hi).dual (incIv_ok P lo hi (P.rank hi)).dual
    (fun j l h => finiteSlots_sub P lo hi (-j) l h) (finiteSlots_dual_closed P lo hi)

lemma finiteToUpperT_f_isIso (lo hi k : ℤ) (hk : lo ≤ k - N) :
    IsIso ((finiteToUpperT P lo hi).f k) := by
  apply totIncl_f_isIso_of_window
  intro j hj l hl
  refine ⟨hl.1, hk.trans (mem_Icc.1 hj).1, ?_⟩
  rcases lt_or_eq_of_le hl.2 with h | rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl, hl.1⟩

lemma upperToFiniteG_f_isIso (lo hi k : ℤ) (hk : lo ≤ -k) :
    IsIso ((upperToFiniteG P lo hi).f k) := by
  apply totRes_f_isIso_of_window
  intro j hj l hl
  refine ⟨hl.1, ?_, ?_⟩
  · have := (mem_Icc.1 hj).2
    omega
  · rcases lt_or_eq_of_le hl.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, h ▸ hl.1⟩

/-- The local trace commutes with the upper-column comparison on both sides. -/
theorem localTotTraceMap_upper_square (hi : ℤ) :
    localTotTraceMap R N P (upperSlots P hi) (upperSlots_ok P hi) ≫
        dualCxMap (N := (N : ℤ)) (fullToUpperT P hi) =
      upperToFullG P hi ≫ localTotTraceMap R N P (allSlots P) (allSlots_ok P) := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
    LinearMap.ext fun x => ?_)
  change localTotPairing P k y.1 (resLin R N (upperSlots P hi) x.1) =
    localTotPairing P k y.1 x.1
  unfold localTotPairing
  rw [totPairing_apply, totPairing_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [resLin_apply]
  split_ifs with h
  · rfl
  · rw [(y.2 (-j) l).2 (by simpa using h), laurentPairing_zero_right,
      laurentPairing_zero_right]

/-- The local trace commutes with the finite-interval comparison on both sides. -/
theorem localTotTraceMap_finite_square (lo hi : ℤ) :
    localTotTraceMap R N P (upperSlots P hi) (upperSlots_ok P hi) ≫
        dualCxMap (N := (N : ℤ)) (finiteToUpperT P lo hi) =
      upperToFiniteG P lo hi ≫ localTotTraceMap R N P (incIv P lo hi (P.rank hi))
        (incIv_ok P lo hi (P.rank hi)) := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
    LinearMap.ext fun x => ?_)
  change localTotPairing P k y.1 x.1 =
    localTotPairing P k (resLin R N (fun j l => incIv P lo hi (P.rank hi) (-j) l) y.1) x.1
  unfold localTotPairing
  rw [totPairing_apply, totPairing_apply]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [resLin_apply]
  split_ifs with h
  · rfl
  · rw [(x.2 j l).2 (by simpa using h), laurentPairing_zero_left,
      laurentPairing_zero_left]

/-- Three adjacent component isomorphisms suffice for a cohomology comparison. -/
lemma quasiIsoAt_of_three_components {K L : CochainComplex (ModuleCat R) ℤ} (u : K ⟶ L)
    (k : ℤ) (hu : ∀ r ∈ Icc (k - 1) (k + 1), IsIso (u.f r)) : QuasiIsoAt u k := by
  let φ := (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℤ)
    (k - 1) k (k + 1)).map u
  haveI : IsIso φ.τ₁ := by
    change IsIso (u.f (k - 1))
    exact hu (k - 1) (mem_Icc.2 ⟨le_rfl, by omega⟩)
  haveI : IsIso φ.τ₂ := by
    change IsIso (u.f k)
    exact hu k (mem_Icc.2 ⟨by omega, by omega⟩)
  haveI : IsIso φ.τ₃ := by
    change IsIso (u.f (k + 1))
    exact hu (k + 1) (mem_Icc.2 ⟨by omega, le_rfl⟩)
  rw [quasiIsoAt_iff' u (k - 1) k (k + 1) (by simp) (by simp)]
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- Dualizing an actual component isomorphism preserves that component isomorphism. -/
lemma dualCxMap_f_isIso {K L : CochainComplex (ModuleCat R) ℤ} (u : K ⟶ L) (M k : ℤ)
    [IsIso (u.f (M - k))] : IsIso ((dualCxMap (N := M) u).f k) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact (asIso (u.f (M - k))).toLinearEquiv.dualMap.bijective

/-- The all-column trace is a quasi-isomorphism. In each cohomology degree, actual comparison
maps identify both sides with one finite interval, including their adjacent differentials. -/
theorem localTotTraceMap_quasiIso (hN : 0 < N) :
    QuasiIso (localTotTraceMap R N P (allSlots P) (allSlots_ok P)) := by
  rw [quasiIso_iff]
  intro k
  let lo : ℤ := -k - 1
  let hi : ℤ := N - k + 1
  haveI : QuasiIsoAt (upperToFullG P hi) k := by
    apply quasiIsoAt_of_three_components
    intro r hr
    apply upperToFullG_f_isIso
    have := (mem_Icc.1 hr).1
    dsimp [hi]
    omega
  haveI : QuasiIsoAt (upperToFiniteG P lo hi) k := by
    apply quasiIsoAt_of_three_components
    intro r hr
    apply upperToFiniteG_f_isIso
    have := (mem_Icc.1 hr).2
    dsimp [lo]
    omega
  haveI : QuasiIsoAt (dualCxMap (N := (N : ℤ)) (fullToUpperT P hi)) k := by
    apply quasiIsoAt_of_three_components
    intro r hr
    haveI := fullToUpperT_f_isIso P hi (N - r) (by
      have := (mem_Icc.1 hr).1
      dsimp [hi]
      omega)
    exact dualCxMap_f_isIso _ _ _
  haveI : QuasiIsoAt (dualCxMap (N := (N : ℤ)) (finiteToUpperT P lo hi)) k := by
    apply quasiIsoAt_of_three_components
    intro r hr
    haveI := finiteToUpperT_f_isIso P lo hi (N - r) (by
      have := (mem_Icc.1 hr).2
      dsimp [lo]
      omega)
    exact dualCxMap_f_isIso _ _ _
  haveI : QuasiIso (localTotTraceMap R N P (incIv P lo hi (P.rank hi))
      (incIv_ok P lo hi (P.rank hi))) := by
    rw [localTotTraceMap_eq_totTraceMap P _ _ (Icc lo hi) (incIv_box P le_rfl (P.rank hi))]
    exact totTraceMap_quasiIso P hN lo hi (by dsimp [lo, hi]; omega)
  haveI : QuasiIsoAt (localTotTraceMap R N P (upperSlots P hi) (upperSlots_ok P hi) ≫
      dualCxMap (N := (N : ℤ)) (finiteToUpperT P lo hi)) k := by
    rw [localTotTraceMap_finite_square]
    infer_instance
  haveI : QuasiIsoAt (localTotTraceMap R N P (upperSlots P hi) (upperSlots_ok P hi)) k :=
    quasiIsoAt_of_comp_right _ (dualCxMap (N := (N : ℤ)) (finiteToUpperT P lo hi)) k
  haveI : QuasiIsoAt (upperToFullG P hi ≫
      localTotTraceMap R N P (allSlots P) (allSlots_ok P)) k := by
    rw [← localTotTraceMap_upper_square]
    infer_instance
  exact quasiIsoAt_of_comp_left (upperToFullG P hi) _ k

end ArithCoh.PNSerre
