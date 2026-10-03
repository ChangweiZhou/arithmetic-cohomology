module

public import RequestProject.PNSerreDuality.LaurentTotal
public import RequestProject.PNSerreDuality.DualShortExact
public import RequestProject.PNSerreDuality.HomologyFiveLemma

/-!
# Derived Serre duality for polynomial complexes on `ℙᴺ` (Laurent model)

For a polynomial complex `P` supported in columns `[lo, hi]` (a bounded complex of finite free
graded `R[X_0,…,X_N]`-modules), the total trace map

`totTraceMap : totG P ⟶ dualCx (totT P) N`

is a quasi-isomorphism (`totTraceMap_quasiIso`), over any commutative ring `R`, `N ≥ 1`.

Proof: filter by slots. Removing the last slot `(hi, r)` gives a short exact sequence of primal
total complexes `0 → slot → T → T' → 0`, a short exact sequence of dual total complexes
`0 → G' → G → slot → 0`, and the trace maps form a morphism from the second to the shifted dual of
the first (which is again short exact, being degreewise split). On the slot it is the shifted
twist duality `slotTraceMap`, a quasi-isomorphism; the middle-term five lemma and induction on
the number of slots finish the proof.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### Restriction to a slot set -/

open scoped Classical in
variable (R N) in
/-- Zero out the slots outside `inc`. -/
def resLin (inc : ℤ → ℕ → Prop) : Amb R N →ₗ[R] Amb R N :=
  LinearMap.pi fun j => LinearMap.pi fun l => if inc j l then ev R N j l else 0

open scoped Classical in
lemma resLin_apply (inc : ℤ → ℕ → Prop) (x : Amb R N) (j : ℤ) (l : ℕ) :
    resLin R N inc x j l = if inc j l then x j l else 0 := by
  unfold resLin
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

section Generic

variable (P : PolyData R N) (vS hS : ℤ → ℤˣ) (hs : SignOK vS hS)

lemma totTerm_mono {inc₁ inc₂ : ℤ → ℕ → Prop} (hsub : ∀ j l, inc₁ j l → inc₂ j l) {k : ℤ}
    {x : Amb R N} (hx : x ∈ totTerm P inc₁ k) : x ∈ totTerm P inc₂ k := by
  intro j l
  refine ⟨fun h2 => ?_, fun h2 => (hx j l).2 fun h1 => h2 (hsub j l h1)⟩
  by_cases h1 : inc₁ j l
  · exact (hx j l).1 h1
  · rw [(hx j l).2 h1]
    exact zero_mem _

lemma resLin_mem {inc₁ inc₂ : ℤ → ℕ → Prop} (hsub : ∀ j l, inc₂ j l → inc₁ j l) {k : ℤ}
    {x : Amb R N} (hx : x ∈ totTerm P inc₁ k) : resLin R N inc₂ x ∈ totTerm P inc₂ k := by
  intro j l
  rw [resLin_apply]
  refine ⟨fun h2 => ?_, fun h2 => if_neg h2⟩
  rw [if_pos h2]
  exact (hx j l).1 (hsub j l h2)

lemma resLin_of_mem {inc : ℤ → ℕ → Prop} {k : ℤ} {x : Amb R N} (hx : x ∈ totTerm P inc k) :
    resLin R N inc x = x := by
  funext j l
  rw [resLin_apply]
  split_ifs with h
  · rfl
  · exact ((hx j l).2 h).symm

variable (R N) in
/-- Inclusion of a slot set closed under the differential. -/
def totIncl {inc₁ inc₂ : ℤ → ℕ → Prop} (ok₁ : IncOK P inc₁) (ok₂ : IncOK P inc₂)
    (hsub : ∀ j l, inc₁ j l → inc₂ j l)
    (hno : ∀ j l l', inc₂ j l → ¬ inc₁ j l → l' < P.rank (j - 1) → ¬ inc₁ (j - 1) l') :
    (totCx R N P inc₁ ok₁ vS hS hs).complex ⟶ (totCx R N P inc₂ ok₂ vS hS hs).complex :=
  GradedCx.hom _ _ (fun _ => LinearMap.id) (fun _ _ hx => totTerm_mono P hsub hx)
    (fun k x hx => by
      change totD P inc₁ vS (hS k) x = totD P inc₂ vS (hS k) x
      funext j l
      rw [totD_apply, totD_apply]
      by_cases h1 : inc₁ j l
      · rw [if_pos h1, if_pos (hsub j l h1)]
      · rw [if_neg h1]
        split_ifs with h2
        · rw [(hx j l).2 h1, map_zero, smul_zero, zero_add, sum_eq_zero, smul_zero]
          intro l' hl'
          rw [(hx (j - 1) l').2 (hno j l l' h2 h1 (mem_range.1 hl')), mulCochain_zero]
        · rfl)

variable (R N) in
/-- Restriction to a slot set closed under the horizontal sources. -/
def totRes {inc₁ inc₂ : ℤ → ℕ → Prop} (ok₁ : IncOK P inc₁) (ok₂ : IncOK P inc₂)
    (hsub : ∀ j l, inc₂ j l → inc₁ j l)
    (hcl : ∀ j l l', inc₂ j l → inc₁ (j - 1) l' → inc₂ (j - 1) l') :
    (totCx R N P inc₁ ok₁ vS hS hs).complex ⟶ (totCx R N P inc₂ ok₂ vS hS hs).complex :=
  GradedCx.hom _ _ (fun _ => resLin R N inc₂) (fun _ _ hx => resLin_mem P hsub hx)
    (fun k x hx => by
      change resLin R N inc₂ (totD P inc₁ vS (hS k) x) =
        totD P inc₂ vS (hS k) (resLin R N inc₂ x)
      funext j l
      rw [resLin_apply, totD_apply, totD_apply]
      by_cases h2 : inc₂ j l
      · rw [if_pos h2, if_pos (hsub j l h2), if_pos h2, resLin_apply, if_pos h2]
        congr 2
        refine sum_congr rfl fun l' _ => ?_
        rw [resLin_apply]
        split_ifs with h'
        · rfl
        · rw [(hx (j - 1) l').2 fun h1 => h' (hcl j l l' h2 h1)]
      · rw [if_neg h2, if_neg h2])

/-- The slot-peeling sequence is short exact. -/
lemma tot_shortExact {inc inc₁ inc₂ : ℤ → ℕ → Prop} (ok : IncOK P inc) (ok₁ : IncOK P inc₁)
    (ok₂ : IncOK P inc₂) (hpart : ∀ j l, inc j l ↔ (inc₁ j l ∨ inc₂ j l))
    (hdisj : ∀ j l, inc₁ j l → ¬ inc₂ j l)
    (hno : ∀ j l l', inc j l → ¬ inc₁ j l → l' < P.rank (j - 1) → ¬ inc₁ (j - 1) l')
    (hcl : ∀ j l l', inc₂ j l → inc (j - 1) l' → inc₂ (j - 1) l') :
    (ShortComplex.mk (totIncl R N P vS hS hs ok₁ ok (fun j l h => (hpart j l).2 (Or.inl h)) hno)
      (totRes R N P vS hS hs ok ok₂ (fun j l h => (hpart j l).2 (Or.inr h)) hcl) (by
        apply HomologicalComplex.hom_ext
        intro k
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change resLin R N inc₂ x.1 = 0
        funext j l
        rw [resLin_apply]
        split_ifs with h
        · exact (x.2 j l).2 fun h1 => hdisj j l h1 h
        · rfl)).ShortExact := by
  refine shortExact_of_degreewise _ _ _ (fun k x y hxy => ?_) (fun k y => ?_) (fun k x hx => ?_)
  · have := congrArg Subtype.val hxy
    exact Subtype.ext this
  · refine ⟨⟨y.1, totTerm_mono P (fun j l h => (hpart j l).2 (Or.inr h)) y.2⟩, ?_⟩
    exact Subtype.ext (resLin_of_mem P y.2)
  · refine ⟨⟨x.1, fun j l => ⟨fun h1 => (x.2 j l).1 ((hpart j l).2 (Or.inl h1)), fun h1 => ?_⟩⟩,
      rfl⟩
    by_cases h : inc j l
    · have h2 : inc₂ j l := ((hpart j l).1 h).resolve_left h1
      have := congrFun (congrFun (congrArg Subtype.val hx) j) l
      change resLin R N inc₂ x.1 j l = 0 at this
      rwa [resLin_apply, if_pos h2] at this
    · exact (x.2 j l).2 h

end Generic

/-! ### Interval and single slot sets -/

section Slots

variable (P : PolyData R N)

/-- The slots of columns `lo ≤ j < hi` and the first `r` slots of column `hi`. -/
def incIv (lo hi : ℤ) (r : ℕ) : ℤ → ℕ → Prop :=
  fun j l => l < P.rank j ∧ lo ≤ j ∧ (j < hi ∨ (j = hi ∧ l < r))

lemma incIv_ok (lo hi : ℤ) (r : ℕ) : IncOK P (incIv P lo hi r) where
  rank _ _ h := h.1
  conv a b c l l' l'' hab hbc ha hc hb := by
    obtain ⟨-, ha1, -⟩ := ha
    obtain ⟨-, -, hc2⟩ := hc
    refine ⟨hb, by omega, Or.inl ?_⟩
    rcases hc2 with h | ⟨h, -⟩ <;> omega

/-- A single slot. -/
def incOne (c : ℤ) (s : ℕ) : ℤ → ℕ → Prop := fun j l => j = c ∧ l = s ∧ s < P.rank c

lemma incOne_ok (c : ℤ) (s : ℕ) : IncOK P (incOne P c s) where
  rank j l h := by
    obtain ⟨rfl, rfl, h⟩ := h
    exact h
  conv a b c' l l' l'' hab hbc ha hc hb := by
    obtain ⟨h1, -, -⟩ := ha
    obtain ⟨h2, -, -⟩ := hc
    omega

lemma incIv_empty (lo : ℤ) (r : ℕ) (j : ℤ) (l : ℕ) : ¬ incIv P lo (lo - 1) r j l := by
  rintro ⟨-, h1, h2 | ⟨h2, -⟩⟩ <;> omega

lemma incIv_zero (lo hi : ℤ) : incIv P lo hi 0 = incIv P lo (hi - 1) (P.rank (hi - 1)) := by
  funext j l
  apply propext
  constructor
  · rintro ⟨h0, h1, h2 | ⟨h2, h3⟩⟩
    · refine ⟨h0, h1, ?_⟩
      by_cases h : j = hi - 1
      · exact Or.inr ⟨h, h ▸ h0⟩
      · exact Or.inl (by omega)
    · omega
  · rintro ⟨h0, h1, h2 | ⟨h2, h3⟩⟩
    · exact ⟨h0, h1, Or.inl (by omega)⟩
    · exact ⟨h0, h1, Or.inl (by omega)⟩

end Slots

/-! ### Isomorphisms of single-slot complexes with shifted twist complexes -/

open scoped Classical in
variable (R N) in
/-- Insert a Čech cochain into one slot. -/
def insLin (c : ℤ) (s : ℕ) : (constSys (Fin (N + 1)) R).Cochain →ₗ[R] Amb R N :=
  LinearMap.pi fun j => LinearMap.pi fun l => if j = c ∧ l = s then LinearMap.id else 0

open scoped Classical in
lemma insLin_apply (c : ℤ) (s : ℕ) (z : (constSys (Fin (N + 1)) R).Cochain) (j : ℤ) (l : ℕ) :
    insLin R N c s z j l = if j = c ∧ l = s then z else 0 := by
  unfold insLin
  simp only [LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Isomorphisms induced by complementary maps of graded complexes. -/
def GradedCx.isoOfHom {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {K : GradedCx R A} {L : GradedCx R B} (f : K.complex ⟶ L.complex) (g : L.complex ⟶ K.complex)
    (hfg : ∀ k (x : K.X k), Subtype.val ((g.f k).hom ((f.f k).hom x)) = x.1)
    (hgf : ∀ k (y : L.X k), Subtype.val ((f.f k).hom ((g.f k).hom y)) = y.1) :
    K.complex ≅ L.complex where
  hom := f
  inv := g
  hom_inv_id := HomologicalComplex.hom_ext _ _ fun k =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (hfg k x))
  inv_hom_id := HomologicalComplex.hom_ext _ _ fun k =>
    ModuleCat.hom_ext (LinearMap.ext fun y => Subtype.ext (hgf k y))

section SlotIso

variable (P : PolyData R N) (c : ℤ) (s : ℕ) (hs : s < P.rank c)
include hs

lemma totD_single_T {k : ℤ} {x : Amb R N} (hx : x ∈ totTerm P (incOne P c s) k) :
    totD P (incOne P c s) (fun j => j.negOnePow) 1 x c s =
      ((c.negOnePow : ℤˣ) : ℤ) • (constSys (Fin (N + 1)) R).d (x c s) := by
  rw [totD_apply, if_pos ⟨rfl, rfl, hs⟩, sum_eq_zero, smul_zero, add_zero]
  intro l' _
  rw [(hx (c - 1) l').2 (fun h => by have := h.1; omega), mulCochain_zero]

lemma totD_single_G {k : ℤ} {y : Amb R N}
    (hy : y ∈ totTerm P.dual (fun j l => incOne P c s (-j) l) k) :
    totD P.dual (fun j l => incOne P c s (-j) l) (fun _ => 1) (((N : ℤ) - k).negOnePow) y (-c) s =
      (((1 : ℤˣ)) : ℤ) • (constSys (Fin (N + 1)) R).d (y (-c) s) := by
  rw [totD_apply, if_pos ⟨by ring, rfl, hs⟩, sum_eq_zero, smul_zero, add_zero]
  intro l' _
  rw [(hy (-c - 1) l').2 (fun h => by have := h.1; omega), mulCochain_zero]

variable (R N) in
/-- A primal single-slot complex is a shifted twist complex. -/
def slotIsoT :
    (totT R N P (incOne P c s) (incOne_ok P c s)).complex ≅
      (slotCx R N (P.deg c) c c.negOnePow).complex :=
  GradedCx.isoOfHom
    (GradedCx.hom _ _ (fun _ => ev R N c s) (fun k x hx => (hx c s).1 ⟨rfl, rfl, hs⟩)
      (fun k x hx => totD_single_T P c s hs hx))
    (GradedCx.hom _ _ (fun _ => insLin R N c s)
      (fun k z hz j l => by
        rw [insLin_apply]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨rfl, rfl, -⟩ := h
          rw [if_pos ⟨rfl, rfl⟩]
          exact hz
        · rw [if_neg]
          rintro ⟨rfl, rfl⟩
          exact h ⟨rfl, rfl, hs⟩)
      (fun k z hz => by
        change insLin R N c s (((c.negOnePow : ℤˣ) : ℤ) • (constSys (Fin (N + 1)) R).d z) =
          totD P (incOne P c s) (fun j => j.negOnePow) 1 (insLin R N c s z)
        funext j l
        rw [insLin_apply, totD_apply]
        by_cases h : j = c ∧ l = s
        · obtain ⟨rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl, hs⟩, insLin_apply, if_pos ⟨rfl, rfl⟩,
            sum_eq_zero, smul_zero, add_zero]
          intro l' _
          rw [insLin_apply, if_neg (fun h => by have := h.1; omega), mulCochain_zero]
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]))
    (fun k x => by
      change insLin R N c s (x.1 c s) = x.1
      funext j l
      rw [insLin_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rfl
      · exact ((x.2 j l).2 fun h' => h ⟨h'.1, h'.2.1⟩).symm)
    (fun k z => by
      change insLin R N c s z.1 c s = z.1
      rw [insLin_apply, if_pos ⟨rfl, rfl⟩])

variable (R N) in
/-- A dual single-slot complex is a shifted twist complex. -/
def slotIsoG :
    (totG R N P (incOne P c s) (incOne_ok P c s)).complex ≅
      (slotCx R N (P.dual.deg (-c)) (-c) 1).complex :=
  GradedCx.isoOfHom
    (GradedCx.hom _ _ (fun _ => ev R N (-c) s)
      (fun k x hx => (hx (-c) s).1 ⟨by ring, rfl, hs⟩)
      (fun k x hx => totD_single_G P c s hs hx))
    (GradedCx.hom _ _ (fun _ => insLin R N (-c) s)
      (fun k z hz j l => by
        rw [insLin_apply]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨h1, rfl, -⟩ := h
          rw [if_pos ⟨by omega, rfl⟩, show j = -c by omega]
          exact hz
        · rw [if_neg]
          rintro ⟨rfl, rfl⟩
          exact h ⟨by ring, rfl, hs⟩)
      (fun k z hz => by
        change insLin R N (-c) s ((((1 : ℤˣ)) : ℤ) • (constSys (Fin (N + 1)) R).d z) =
          totD P.dual (fun j l => incOne P c s (-j) l) (fun _ => 1) (((N : ℤ) - k).negOnePow)
            (insLin R N (-c) s z)
        funext j l
        rw [insLin_apply, totD_apply]
        by_cases h : j = -c ∧ l = s
        · obtain ⟨rfl, rfl⟩ := h
          rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨by ring, rfl, hs⟩, insLin_apply, if_pos ⟨rfl, rfl⟩,
            sum_eq_zero, smul_zero, add_zero]
          intro l' _
          rw [insLin_apply, if_neg (fun h => by have := h.1; omega), mulCochain_zero]
        · rw [if_neg h, if_neg (fun h' => h ⟨by have := h'.1; omega, h'.2.1⟩)]))
    (fun k x => by
      change insLin R N (-c) s (x.1 (-c) s) = x.1
      funext j l
      rw [insLin_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        rfl
      · exact ((x.2 j l).2 fun h' => h ⟨by have := h'.1; omega, h'.2.1⟩).symm)
    (fun k z => by
      change insLin R N (-c) s z.1 (-c) s = z.1
      rw [insLin_apply, if_pos ⟨rfl, rfl⟩])

end SlotIso

/-! ### The induction -/

/-- The shifted dual of an isomorphism. -/
def dualCxIso {K L : CochainComplex (ModuleCat.{0} R) ℤ} (e : K ≅ L) (M : ℤ) :
    dualCx L M ≅ dualCx K M where
  hom := dualCxMap e.hom
  inv := dualCxMap e.inv
  hom_inv_id := by rw [← dualCxMap_comp, e.inv_hom_id, dualCxMap_id]
  inv_hom_id := by rw [← dualCxMap_comp, e.hom_inv_id, dualCxMap_id]

section Induction

variable (P : PolyData R N)

/-- **Single slot.** -/
theorem totTraceMap_single_quasiIso (hN : 0 < N) (c : ℤ) (s : ℕ) (hs : s < P.rank c)
    (B : Finset ℤ) (hcB : c ∈ B) (hB : ∀ j l, incOne P c s j l → j ∈ B) :
    QuasiIso (totTraceMap R N P (incOne P c s) (incOne_ok P c s) B hB) := by
  have hab : P.deg c + P.dual.deg (-c) = -(N : ℤ) - 1 := by
    simp only [PolyData.dual_deg, neg_neg]
    ring
  haveI := slotTraceMap_quasiIso (R := R) hN hab c
  have heq : totTraceMap R N P (incOne P c s) (incOne_ok P c s) B hB =
      (slotIsoG R N P c s hs).hom ≫ slotTraceMap R N (P.deg c) (P.dual.deg (-c)) c ≫
        (dualCxIso (slotIsoT R N P c s hs) N).hom := by
    refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
      LinearMap.ext fun x => ?_)
    rw [totTraceMap_apply]
    change _ = laurentPairing (N - k - c).toNat (x.1 c s) (y.1 (-c) s)
    rw [sum_eq_single c, sum_eq_single s]
    · intro l _ hl
      rw [(x.2 c l).2 (fun h => hl h.2.1), laurentPairing_zero_left]
    · intro h
      exact absurd (mem_range.2 hs) h
    · intro j _ hj
      refine sum_eq_zero fun l _ => ?_
      rw [(x.2 j l).2 (fun h => hj h.1), laurentPairing_zero_left]
    · intro h
      exact absurd hcB h
  rw [heq]
  infer_instance

/-- **No slots.** -/
theorem totTraceMap_empty_quasiIso (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) (B : Finset ℤ)
    (hB : ∀ j l, inc j l → j ∈ B) (hempty : ∀ j l, ¬ inc j l) :
    QuasiIso (totTraceMap R N P inc ok B hB) := by
  have : ∀ k, IsIso ((totTraceMap R N P inc ok B hB).f k) := by
    intro k
    rw [ConcreteCategory.isIso_iff_bijective]
    have hG : ∀ y : (totG R N P inc ok).X k, y = 0 := fun y =>
      Subtype.ext (funext fun j => funext fun l => (y.2 j l).2 (hempty (-j) l))
    have hT : ∀ x : (totT R N P inc ok).X (N - k), x = 0 := fun x =>
      Subtype.ext (funext fun j => funext fun l => (x.2 j l).2 (hempty j l))
    refine ⟨fun y y' _ => by rw [hG y, hG y'], fun φ => ⟨0, ?_⟩⟩
    apply LinearMap.ext
    intro x
    rw [map_zero, hT x, map_zero, map_zero]
  haveI : IsIso (totTraceMap R N P inc ok B hB) := HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-- **Removing the last slot.** -/
theorem totTraceMap_step (hN : 0 < N) (lo hi : ℤ) (hlo : lo ≤ hi) (r : ℕ) (hr : r < P.rank hi)
    (B : Finset ℤ) (hiB : hi ∈ B) (hB : ∀ j l, incIv P lo hi (r + 1) j l → j ∈ B)
    (hB' : ∀ j l, incIv P lo hi r j l → j ∈ B)
    (ih : QuasiIso (totTraceMap R N P (incIv P lo hi r) (incIv_ok P lo hi r) B hB')) :
    QuasiIso (totTraceMap R N P (incIv P lo hi (r + 1)) (incIv_ok P lo hi (r + 1)) B hB) := by
  -- the slot decomposition
  have hpart : ∀ j l, incIv P lo hi (r + 1) j l ↔ (incOne P hi r j l ∨ incIv P lo hi r j l) := by
    intro j l
    constructor
    · rintro ⟨h0, h1, h2 | ⟨rfl, h3⟩⟩
      · exact Or.inr ⟨h0, h1, Or.inl h2⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 h3 with h | h
        · exact Or.inr ⟨h0, h1, Or.inr ⟨rfl, h⟩⟩
        · exact Or.inl ⟨rfl, h, hr⟩
    · rintro (⟨rfl, rfl, h⟩ | ⟨h0, h1, h2 | ⟨h2, h3⟩⟩)
      · exact ⟨h, hlo, Or.inr ⟨rfl, Nat.lt_succ_self _⟩⟩
      · exact ⟨h0, h1, Or.inl h2⟩
      · exact ⟨h0, h1, Or.inr ⟨h2, by omega⟩⟩
  have hdisj : ∀ j l, incOne P hi r j l → ¬ incIv P lo hi r j l := by
    rintro j l ⟨rfl, rfl, -⟩ ⟨-, -, h | ⟨-, h⟩⟩ <;> omega
  -- primal sequence: slot ⟶ T ⟶ T'
  have hnoT : ∀ j l l', incIv P lo hi (r + 1) j l → ¬ incOne P hi r j l →
      l' < P.rank (j - 1) → ¬ incOne P hi r (j - 1) l' := by
    rintro j l l' ⟨-, -, h | ⟨h, -⟩⟩ - - ⟨h', -, -⟩ <;> omega
  have hclT : ∀ j l l', incIv P lo hi r j l → incIv P lo hi (r + 1) (j - 1) l' →
      incIv P lo hi r (j - 1) l' := by
    rintro j l l' ⟨-, -, h | ⟨h, -⟩⟩ ⟨h0', h1', -⟩
    · exact ⟨h0', h1', Or.inl (by omega)⟩
    · exact ⟨h0', h1', Or.inl (by omega)⟩
  let inclT := totIncl R N P (fun j => j.negOnePow) (fun _ => 1) signOK_T (incOne_ok P hi r)
    (incIv_ok P lo hi (r + 1)) (fun j l h => (hpart j l).2 (Or.inl h)) hnoT
  let resT := totRes R N P (fun j => j.negOnePow) (fun _ => 1) signOK_T (incIv_ok P lo hi (r + 1))
    (incIv_ok P lo hi r) (fun j l h => (hpart j l).2 (Or.inr h)) hclT
  -- dual sequence: G' ⟶ G ⟶ slot
  have hpartG : ∀ j l, incIv P lo hi (r + 1) (-j) l ↔
      (incIv P lo hi r (-j) l ∨ incOne P hi r (-j) l) := fun j l => (hpart (-j) l).trans Or.comm
  have hdisjG : ∀ j l, incIv P lo hi r (-j) l → ¬ incOne P hi r (-j) l :=
    fun j l h h' => hdisj (-j) l h' h
  have hnoG : ∀ j l l', incIv P lo hi (r + 1) (-j) l → ¬ incIv P lo hi r (-j) l →
      l' < P.dual.rank (j - 1) → ¬ incIv P lo hi r (-(j - 1)) l' := by
    intro j l l' h h' _ h''
    have h1 : incOne P hi r (-j) l := ((hpart (-j) l).1 h).resolve_right h'
    obtain ⟨-, -, h2 | ⟨h2, -⟩⟩ := h''
    · have := h1.1
      omega
    · have := h1.1
      omega
  have hclG : ∀ j l l', incOne P hi r (-j) l → incIv P lo hi (r + 1) (-(j - 1)) l' →
      incOne P hi r (-(j - 1)) l' := by
    rintro j l l' ⟨h1, -, -⟩ ⟨-, -, h2 | ⟨h2, -⟩⟩ <;> omega
  have hS₁ := tot_shortExact P.dual (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow) signOK_G
    (incIv_ok P lo hi (r + 1)).dual (incIv_ok P lo hi r).dual (incOne_ok P hi r).dual
    hpartG hdisjG hnoG hclG
  -- the shifted dual of the primal sequence
  have hS₂ := dualCx_shortExact inclT resT (by
      apply HomologicalComplex.hom_ext
      intro k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change resLin R N (incIv P lo hi r) x.1 = 0
      funext j l
      rw [resLin_apply]
      split_ifs with h
      · exact (x.2 j l).2 fun h1 => hdisj j l h1 h
      · rfl) N
    (fun k => { toFun := fun y => ⟨y.1, totTerm_mono P (fun j l h => (hpart j l).2 (Or.inr h)) y.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl })
    (fun k => { toFun := fun x => ⟨resLin R N (incOne P hi r) x.1,
                  resLin_mem P (fun j l h => (hpart j l).2 (Or.inl h)) x.2⟩
                map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
                map_smul' := fun a x => Subtype.ext (map_smul _ a x.1) })
    (fun k y => Subtype.ext (resLin_of_mem P y.2))
    (fun k x => Subtype.ext (resLin_of_mem P x.2))
    (fun k x => by
      apply Subtype.ext
      change resLin R N (incOne P hi r) x.1 + resLin R N (incIv P lo hi r) x.1 = x.1
      funext j l
      rw [Pi.add_apply, Pi.add_apply, resLin_apply, resLin_apply]
      by_cases h1 : incOne P hi r j l
      · rw [if_pos h1, if_neg (hdisj j l h1), add_zero]
      · by_cases h2 : incIv P lo hi r j l
        · rw [if_neg h1, if_pos h2, zero_add]
        · rw [if_neg h1, if_neg h2, add_zero]
          exact ((x.2 j l).2 fun h => (((hpart j l).1 h).elim h1 h2)).symm)
  -- the morphism of short exact sequences
  have hBs : ∀ j l, incOne P hi r j l → j ∈ B := fun j l h => by rw [h.1]; exact hiB
  have hsingle := totTraceMap_single_quasiIso P hN hi r hr B hiB hBs
  exact quasiIso_τ₂_of hS₁ hS₂
    { τ₁ := totTraceMap R N P (incIv P lo hi r) (incIv_ok P lo hi r) B hB'
      τ₂ := totTraceMap R N P (incIv P lo hi (r + 1)) (incIv_ok P lo hi (r + 1)) B hB
      τ₃ := totTraceMap R N P (incOne P hi r) (incOne_ok P hi r) B hBs
      comm₁₂ := by
        refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
          LinearMap.ext fun x => ?_)
        change ((totTraceMap R N P (incIv P lo hi r) (incIv_ok P lo hi r) B hB').f k).hom y
            ((resT.f (N - k)).hom x) =
          ((totTraceMap R N P (incIv P lo hi (r + 1)) (incIv_ok P lo hi (r + 1)) B hB).f k).hom
            ⟨y.1, totTerm_mono P.dual (fun j l h => (hpartG j l).2 (Or.inl h)) y.2⟩ x
        rw [totTraceMap_apply, totTraceMap_apply]
        refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        change laurentPairing _ (resLin R N (incIv P lo hi r) x.1 j l) _ = _
        rw [resLin_apply]
        split_ifs with h
        · rfl
        · rw [(y.2 (-j) l).2 (by simpa using h), laurentPairing_zero_right,
            laurentPairing_zero_right]
      comm₂₃ := by
        refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
          LinearMap.ext fun x => ?_)
        change ((totTraceMap R N P (incIv P lo hi (r + 1)) (incIv_ok P lo hi (r + 1)) B hB).f k).hom
            y ((inclT.f (N - k)).hom x) =
          ((totTraceMap R N P (incOne P hi r) (incOne_ok P hi r) B hBs).f k).hom
            ⟨resLin R N (fun j l => incOne P hi r (-j) l) y.1,
              resLin_mem P.dual (fun j l h => (hpartG j l).2 (Or.inr h)) y.2⟩ x
        rw [totTraceMap_apply, totTraceMap_apply]
        refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
        change _ = laurentPairing _ _ (resLin R N (fun j l => incOne P hi r (-j) l) y.1 (-j) l)
        rw [resLin_apply]
        split_ifs with h
        · rfl
        · change laurentPairing _ (x.1 j l) _ = laurentPairing _ (x.1 j l) _
          rw [(x.2 j l).2 (by simpa using h), laurentPairing_zero_left,
            laurentPairing_zero_left] } ih hsingle

end Induction


end ArithCoh.PNSerre
