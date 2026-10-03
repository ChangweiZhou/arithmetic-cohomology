module

public import RequestProject.PNSerreDuality.LaurentSlot

/-!
# Total complexes of polynomial complexes, in Laurent coordinates

A `PolyData` is a bounded complex of finite free graded `R[X_0,…,X_N]`-modules: column `j`
is `S(deg j)^{rank j}` and the map from column `j - 1` to column `j` is a matrix `mat j` of
homogeneous polynomials, with consecutive products zero. Applying the Laurent Čech complex
columnwise and totalizing gives an actual `CochainComplex (ModuleCat R) ℤ`.

The ambient module is `ℤ → ℕ → Cochain` (column, slot); a *slot set* `inc` selects the slots that
are present. Two sign conventions are used:

* the primal total complex `totT`: `D = (-1)^j d_Čech + d_hor`;
* the dual total complex `totG` (of the transposed data `PolyData.dual`, columns negated):
  `D = d_Čech + (-1)^{N-k} d_hor` in total degree `k`.

With these conventions the unsigned sum of the column trace pairings is a chain map
`totTraceMap : totG ⟶ dualCx totT N` (no sign corrections).
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### Multiplying cochains by a Laurent sum -/

variable (R N) in
/-- Multiplication of every component by a fixed Laurent sum, as a linear map. -/
def mulLin (σ : L (Fin (N + 1)) R) :
    (constSys (Fin (N + 1)) R).Cochain →ₗ[R] (constSys (Fin (N + 1)) R).Cochain where
  toFun := mulCochain σ
  map_add' x y := by
    funext I
    change toLaurentAlg σ * toLaurentAlg (x I + y I) =
      toLaurentAlg σ * toLaurentAlg (x I) + toLaurentAlg σ * toLaurentAlg (y I)
    rw [toLaurentAlg_add, mul_add]
  map_smul' r x := by
    funext I
    change toLaurentAlg σ * toLaurentAlg (r • x I) = r • (toLaurentAlg σ * toLaurentAlg (x I))
    rw [toLaurentAlg_smul, mul_smul_comm]

@[simp] lemma mulLin_apply (σ : L (Fin (N + 1)) R) (x : (constSys (Fin (N + 1)) R).Cochain) :
    mulLin R N σ x = mulCochain σ x := rfl

lemma mulCochain_zero (σ : L (Fin (N + 1)) R) :
    mulCochain σ (0 : (constSys (Fin (N + 1)) R).Cochain) = 0 :=
  (mulLin R N σ).map_zero

lemma d_mulCochain (σ : L (Fin (N + 1)) R) (x : (constSys (Fin (N + 1)) R).Cochain) :
    (constSys (Fin (N + 1)) R).d (mulCochain σ x) =
      mulCochain σ ((constSys (Fin (N + 1)) R).d x) := by
  funext J
  change ∑ i ∈ J, sgn i (J.erase i) • (toLaurentAlg σ * toLaurentAlg (x (J.erase i))) =
    toLaurentAlg σ * ∑ i ∈ J, sgn i (J.erase i) • toLaurentAlg (x (J.erase i))
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm]

lemma mulCochain_mulCochain (σ τ : L (Fin (N + 1)) R) (x : (constSys (Fin (N + 1)) R).Cochain) :
    mulCochain σ (mulCochain τ x) = mulCochain (toLaurentAlg σ * toLaurentAlg τ) x := by
  funext I
  change toLaurentAlg σ * (toLaurentAlg τ * toLaurentAlg (x I)) =
    (toLaurentAlg σ * toLaurentAlg τ) * toLaurentAlg (x I)
  rw [mul_assoc]

lemma mulCochain_sum_left {ι : Type*} (s : Finset ι) (σ : ι → L (Fin (N + 1)) R)
    (x : (constSys (Fin (N + 1)) R).Cochain) :
    mulCochain (∑ i ∈ s, toLaurentAlg (σ i)) x = ∑ i ∈ s, mulCochain (σ i) x := by
  funext I
  rw [Finset.sum_apply]
  change toLaurentAlg (∑ i ∈ s, toLaurentAlg (σ i)) * toLaurentAlg (x I) =
    ∑ i ∈ s, toLaurentAlg (σ i) * toLaurentAlg (x I)
  rw [← Finset.sum_mul]
  rfl

/-- Multiplication by a homogeneous polynomial of degree `e` maps degree-`n` Laurent cochains to
degree-`n + e` Laurent cochains. -/
lemma mulCochain_mem {σ : L (Fin (N + 1)) R} {e n m k : ℤ}
    (hσ : ∀ α ∈ σ.support, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = e) (hm : n + e = m)
    {x : (constSys (Fin (N + 1)) R).Cochain} (hx : x ∈ laurentTerm R N n k) :
    mulCochain σ x ∈ laurentTerm R N m k := by
  refine ⟨fun I γ hγ => ?_, fun I hI => ?_⟩
  · have := AddMonoidAlgebra.support_mul (toLaurentAlg σ) (toLaurentAlg (x I)) hγ
    obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.1 this
    obtain ⟨hα0, hαs⟩ := hσ α hα
    obtain ⟨hβs, hβn⟩ := hx.1 I β hβ
    refine ⟨?_, fun i hi => hβn (mem_neg.2 ?_)⟩
    · simp only [Pi.add_apply, sum_add_distrib]
      omega
    · have := mem_neg.1 hi
      simp only [Pi.add_apply] at this
      linarith [hα0 i]
  · change toLaurentAlg σ * toLaurentAlg (x I) = 0
    rw [hx.2 I hI, toLaurentAlg_zero, mul_zero]

/-! ### Polynomial complexes -/

variable (R N) in
/-- A bounded complex of finite free graded modules over `R[X_0,…,X_N]`, by its matrices. -/
structure PolyData where
  /-- Column `j` is `S(deg j)^{rank j}`. -/
  deg : ℤ → ℤ
  rank : ℤ → ℕ
  /-- Entry `(l, l')` of the map from column `j - 1` to column `j`. -/
  mat : ℤ → ℕ → ℕ → L (Fin (N + 1)) R
  mat_poly : ∀ j l l', ∀ α ∈ (mat j l l').support,
    (∀ i, 0 ≤ α i) ∧ ∑ i, α i = deg j - deg (j - 1)
  mat_mul : ∀ j l l'', l < rank j → l'' < rank (j - 1 - 1) →
    ∑ l' ∈ range (rank (j - 1)), toLaurentAlg (mat j l l') * toLaurentAlg (mat (j - 1) l' l'') = 0

namespace PolyData

variable (P : PolyData R N)

/-- **The dual polynomial complex** `Hom(E, S(-N-1))` with negated columns: column `j` is
`S(-deg(-j) - N - 1)^{rank(-j)}`, maps are the transposed matrices. -/
def dual : PolyData R N where
  deg j := -P.deg (-j) - N - 1
  rank j := P.rank (-j)
  mat j l l' := P.mat (1 - j) l' l
  mat_poly j l l' α hα := by
    obtain ⟨h1, h2⟩ := P.mat_poly (1 - j) l' l α hα
    refine ⟨h1, ?_⟩
    rw [h2, show 1 - j - 1 = -j by ring, show -(j - 1) = 1 - j by ring]
    ring
  mat_mul j l l'' hl hl'' := by
    have h := P.mat_mul (2 - j) l'' l (by rwa [show -(j - 1 - 1) = 2 - j by ring] at hl'')
      (by rwa [show 2 - j - 1 - 1 = -j by ring])
    rw [show 2 - j - 1 = 1 - j by ring] at h
    rw [show -(j - 1) = 1 - j by ring]
    rw [← h]
    refine sum_congr rfl fun l' _ => ?_
    rw [show 1 - (j - 1) = 2 - j by ring, mul_comm]

@[simp] lemma dual_deg (j : ℤ) : P.dual.deg j = -P.deg (-j) - N - 1 := rfl
@[simp] lemma dual_rank (j : ℤ) : P.dual.rank j = P.rank (-j) := rfl
@[simp] lemma dual_mat (j : ℤ) (l l' : ℕ) : P.dual.mat j l l' = P.mat (1 - j) l' l := rfl

end PolyData

/-- Admissible slot sets: slots lie below the rank, and columns are convex. -/
structure IncOK (P : PolyData R N) (inc : ℤ → ℕ → Prop) : Prop where
  rank : ∀ j l, inc j l → l < P.rank j
  conv : ∀ a b c l l' l'', a + 1 = b → b + 1 = c → inc a l → inc c l'' → l' < P.rank b →
    inc b l'

lemma IncOK.dual {P : PolyData R N} {inc : ℤ → ℕ → Prop} (h : IncOK P inc) :
    IncOK P.dual (fun j l => inc (-j) l) where
  rank j l hjl := h.rank (-j) l hjl
  conv a b c l l' l'' hab hbc ha hc hb :=
    h.conv (-c) (-b) (-a) l'' l' l (by omega) (by omega) hc ha hb

/-! ### The total complex -/

variable (R N) in
/-- The ambient module of total cochains: column, slot, Čech cochain. -/
abbrev Amb := ℤ → ℕ → (constSys (Fin (N + 1)) R).Cochain

variable (R N) in
/-- Evaluation at a slot. -/
def ev (j : ℤ) (l : ℕ) : Amb R N →ₗ[R] (constSys (Fin (N + 1)) R).Cochain :=
  (LinearMap.proj (R := R) (φ := fun _ : ℕ => (constSys (Fin (N + 1)) R).Cochain) l).comp
    (LinearMap.proj (R := R) (φ := fun _ : ℤ => ℕ → (constSys (Fin (N + 1)) R).Cochain) j)

@[simp] lemma ev_apply (j : ℤ) (l : ℕ) (x : Amb R N) : ev R N j l x = x j l := rfl

/-- The term of total degree `k`: slot `(j, l)` carries Čech degree `k - j`. -/
def totTerm (P : PolyData R N) (inc : ℤ → ℕ → Prop) (k : ℤ) : Submodule R (Amb R N) where
  carrier := {x | ∀ j l, (inc j l → x j l ∈ laurentTerm R N (P.deg j) (k - j)) ∧
    (¬ inc j l → x j l = 0)}
  zero_mem' j l := ⟨fun _ => zero_mem _, fun _ => rfl⟩
  add_mem' {x y} hx hy j l := ⟨fun h => add_mem ((hx j l).1 h) ((hy j l).1 h), fun h => by
    change x j l + y j l = 0
    rw [(hx j l).2 h, (hy j l).2 h, add_zero]⟩
  smul_mem' r x hx j l := ⟨fun h => Submodule.smul_mem _ r ((hx j l).1 h), fun h => by
    change r • x j l = 0
    rw [(hx j l).2 h, smul_zero]⟩

open scoped Classical in
/-- The total differential leaving degree `k`, with vertical signs `vS` and horizontal sign `h`. -/
def totD (P : PolyData R N) (inc : ℤ → ℕ → Prop) (vS : ℤ → ℤˣ) (h : ℤˣ) :
    Amb R N →ₗ[R] Amb R N :=
  LinearMap.pi fun j => LinearMap.pi fun l =>
    if inc j l then
      ((vS j : ℤ) • (constSys (Fin (N + 1)) R).d.comp (ev R N j l)) +
        (h : ℤ) • ∑ l' ∈ range (P.rank (j - 1)), (mulLin R N (P.mat j l l')).comp (ev R N (j - 1) l')
    else 0

open scoped Classical in
lemma totD_apply (P : PolyData R N) (inc : ℤ → ℕ → Prop) (vS : ℤ → ℤˣ) (h : ℤˣ) (x : Amb R N)
    (j : ℤ) (l : ℕ) :
    totD P inc vS h x j l = if inc j l then
      (vS j : ℤ) • (constSys (Fin (N + 1)) R).d (x j l) +
        (h : ℤ) • ∑ l' ∈ range (P.rank (j - 1)), mulCochain (P.mat j l l') (x (j - 1) l')
    else 0 := by
  unfold totD
  simp only [LinearMap.pi_apply]
  split_ifs
  · simp [LinearMap.sum_apply]
  · rfl

/-- Sign compatibility making the total differential square to zero. -/
def SignOK (vS hS : ℤ → ℤˣ) : Prop := ∀ j k, (vS j : ℤ) * hS k = -((hS (k + 1) : ℤ) * vS (j - 1))

lemma totD_mem (P : PolyData R N) {inc : ℤ → ℕ → Prop} (vS : ℤ → ℤˣ) (h : ℤˣ) {k : ℤ}
    {x : Amb R N} (hx : x ∈ totTerm P inc k) : totD P inc vS h x ∈ totTerm P inc (k + 1) := by
  intro j l
  refine ⟨fun hjl => ?_, fun hjl => ?_⟩
  · rw [totD_apply, if_pos hjl]
    refine add_mem (zsmul_mem ?_ _) (zsmul_mem (sum_mem fun l' _ => ?_) _)
    · have := laurentTerm_d ((hx j l).1 hjl)
      rwa [show k - j + 1 = k + 1 - j by ring] at this
    · by_cases h' : inc (j - 1) l'
      · have := (hx (j - 1) l').1 h'
        rw [show k - (j - 1) = k + 1 - j by ring] at this
        exact mulCochain_mem (P.mat_poly j l l') (by ring) this
      · rw [(hx (j - 1) l').2 h', mulCochain_zero]
        exact zero_mem _
  · rw [totD_apply, if_neg hjl]

lemma mulCochain_add' (σ : L (Fin (N + 1)) R) (u v : (constSys (Fin (N + 1)) R).Cochain) :
    mulCochain σ (u + v) = mulCochain σ u + mulCochain σ v := map_add (mulLin R N σ) u v

lemma mulCochain_zsmul' (σ : L (Fin (N + 1)) R) (n : ℤ) (u : (constSys (Fin (N + 1)) R).Cochain) :
    mulCochain σ (n • u) = n • mulCochain σ u := map_zsmul (mulLin R N σ) n u

lemma mulCochain_sum' {ι : Type*} (σ : L (Fin (N + 1)) R) (s : Finset ι)
    (f : ι → (constSys (Fin (N + 1)) R).Cochain) :
    mulCochain σ (∑ i ∈ s, f i) = ∑ i ∈ s, mulCochain σ (f i) := map_sum (mulLin R N σ) f s

lemma totD_totD (P : PolyData R N) {inc : ℤ → ℕ → Prop} (ok : IncOK P inc) {vS hS : ℤ → ℤˣ}
    (hs : SignOK vS hS) {k : ℤ} {x : Amb R N} (hx : x ∈ totTerm P inc k) :
    totD P inc vS (hS (k + 1)) (totD P inc vS (hS k) x) = 0 := by
  funext j l
  rw [totD_apply]
  split_ifs with hjl
  · have hinner : ∀ l' ∈ range (P.rank (j - 1)), totD P inc vS (hS k) x (j - 1) l' =
        (vS (j - 1) : ℤ) • (constSys (Fin (N + 1)) R).d (x (j - 1) l') +
          (hS k : ℤ) • ∑ l'' ∈ range (P.rank (j - 1 - 1)),
            mulCochain (P.mat (j - 1) l' l'') (x (j - 1 - 1) l'') := by
      intro l' hl'
      rw [totD_apply]
      split_ifs with h'
      · rfl
      · have h0 : x (j - 1) l' = 0 := (hx (j - 1) l').2 h'
        have h2 : ∀ l'', x (j - 1 - 1) l'' = 0 := fun l'' => (hx _ l'').2 fun h =>
          h' (ok.conv (j - 1 - 1) (j - 1) j l'' l' l (by ring) (by ring) h hjl (mem_range.1 hl'))
        simp [h0, h2, mulCochain_zero]
    rw [sum_congr rfl fun l' hl' => congrArg _ (hinner l' hl'), totD_apply, if_pos hjl]
    have hB : ∑ l' ∈ range (P.rank (j - 1)), ∑ l'' ∈ range (P.rank (j - 1 - 1)),
        mulCochain (P.mat j l l') (mulCochain (P.mat (j - 1) l' l'') (x (j - 1 - 1) l'')) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun l'' hl'' => ?_
      simp_rw [mulCochain_mulCochain]
      have hm := P.mat_mul j l l'' (ok.rank j l hjl) (mem_range.1 hl'')
      funext I
      rw [Finset.sum_apply]
      change ∑ l' ∈ range (P.rank (j - 1)), (toLaurentAlg (P.mat j l l') *
          toLaurentAlg (P.mat (j - 1) l' l'')) * toLaurentAlg (x (j - 1 - 1) l'' I) = 0
      rw [← Finset.sum_mul, hm, zero_mul]
    simp only [map_add, map_zsmul, map_sum, (constSys (Fin (N + 1)) R).d_d, smul_zero, zero_add,
      d_mulCochain, mulCochain_add', mulCochain_zsmul', mulCochain_sum', smul_add,
      sum_add_distrib, smul_sum, smul_smul]
    have hB' := congrArg (fun z => ((hS (k + 1) : ℤ) * (hS k : ℤ)) • z) hB
    simp only [smul_sum, smul_zero] at hB'
    rw [hB', add_zero, ← sum_add_distrib, Pi.zero_apply, Pi.zero_apply]
    refine sum_eq_zero fun l' _ => ?_
    rw [← add_smul, hs j k, mul_comm ((hS (k + 1) : ℤ)), neg_add_cancel, zero_smul]
  · rfl

variable (R N) in
/-- **The total complex** of a polynomial complex on a slot set, with sign data. -/
def totCx (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) (vS hS : ℤ → ℤˣ)
    (hs : SignOK vS hS) : GradedCx R (Amb R N) where
  X k := totTerm P inc k
  D k := totD P inc vS (hS k)
  D_mem _ _ hx := totD_mem P vS _ hx
  D_D _ _ hx := totD_totD P ok hs hx

lemma signOK_T : SignOK (fun j => j.negOnePow) (fun _ => 1) := by
  intro j k
  simp only [Units.val_one, mul_one, one_mul]
  rw [show j = (j - 1) + 1 by ring, Int.negOnePow_succ, Units.val_neg]
  simp

lemma signOK_G : SignOK (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow) := by
  intro j k
  simp only [Units.val_one, mul_one, one_mul]
  rw [show (N : ℤ) - k = ((N : ℤ) - (k + 1)) + 1 by ring, Int.negOnePow_succ, Units.val_neg]

variable (R N) in
/-- **The primal total complex** `D = (-1)^j d_Čech + d_hor`. -/
def totT (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) : GradedCx R (Amb R N) :=
  totCx R N P inc ok (fun j => j.negOnePow) (fun _ => 1) signOK_T

variable (R N) in
/-- **The dual total complex** of the transposed data with negated columns,
`D = d_Čech + (-1)^{N-k} d_hor`. -/
def totG (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) : GradedCx R (Amb R N) :=
  totCx R N P.dual (fun j l => inc (-j) l) ok.dual (fun _ => 1) (fun k => ((N : ℤ) - k).negOnePow)
    signOK_G

/-! ### The total trace pairing -/

variable (R N) in
/-- The total trace pairing in degree `k`: column `j` of the primal complex against column `-j`
of the dual complex, slot by slot. -/
def totPairing (P : PolyData R N) (B : Finset ℤ) (k : ℤ) : Amb R N →ₗ[R] Amb R N →ₗ[R] R :=
  ∑ j ∈ B, ∑ l ∈ range (P.rank j),
    (laurentPairingBilin R N (N - k - j).toNat).flip.compl₁₂ (ev R N (-j) l) (ev R N j l)

lemma totPairing_apply (P : PolyData R N) (B : Finset ℤ) (k : ℤ) (y x : Amb R N) :
    totPairing R N P B k y x =
      ∑ j ∈ B, ∑ l ∈ range (P.rank j), laurentPairing (N - k - j).toNat (x j l) (y (-j) l) := by
  simp [totPairing, LinearMap.sum_apply]

/-- Shifting the summation index by one, for a summand supported on consecutive members. -/
lemma sum_shift_one {M : Type*} [AddCommMonoid M] (B : Finset ℤ) (h : ℤ → M)
    (hB : ∀ j, h j ≠ 0 → j ∈ B ∧ j + 1 ∈ B) :
    ∑ j ∈ B, h (j - 1) = ∑ j ∈ B, h j := by
  refine Finset.sum_bij_ne_zero (fun a _ _ => a - 1) (fun a _ ha => (hB _ ha).1)
    (fun a _ _ b _ _ hab => by simpa using hab) (fun b _ hb => ⟨b + 1, ?_, ?_, ?_⟩)
    (fun _ _ _ => rfl)
  · exact (hB b hb).2
  · simpa using hb
  · simp

lemma laurentPairing_zero_left (p : ℕ) (y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p 0 y = 0 := (laurentPairingBilin R N p).map_zero₂ y

lemma laurentPairing_zero_right (p : ℕ) (x : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x 0 = 0 := (laurentPairingBilin R N p x).map_zero

lemma laurentPairing_sum_left {ι : Type*} (p : ℕ) (s : Finset ι)
    (f : ι → (constSys (Fin (N + 1)) R).Cochain) (y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p (∑ i ∈ s, f i) y = ∑ i ∈ s, laurentPairing p (f i) y :=
  map_sum ((laurentPairingBilin R N p).flip y) f s

lemma laurentPairing_sum_right {ι : Type*} (p : ℕ) (s : Finset ι)
    (x : (constSys (Fin (N + 1)) R).Cochain) (f : ι → (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x (∑ i ∈ s, f i) = ∑ i ∈ s, laurentPairing p x (f i) :=
  map_sum (laurentPairingBilin R N p x) f s

lemma laurentPairing_zsmul_left (p : ℕ) (n : ℤ) (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p (n • x) y = n • laurentPairing p x y :=
  map_zsmul ((laurentPairingBilin R N p).flip y) n x

lemma laurentPairing_zsmul_right (p : ℕ) (n : ℤ) (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x (n • y) = n • laurentPairing p x y :=
  map_zsmul (laurentPairingBilin R N p x) n y

lemma laurentPairing_add_right' (p : ℕ) (x y y' : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x (y + y') = laurentPairing p x y + laurentPairing p x y' :=
  laurentPairing_add_right p x y y'

/-- **The total trace pairing is compatible with the differentials.** -/
theorem totPairing_chain (P : PolyData R N) {inc : ℤ → ℕ → Prop} (ok : IncOK P inc)
    (B : Finset ℤ) (hB : ∀ j l, inc j l → j ∈ B) (i : ℤ) (y x : Amb R N)
    (hy : y ∈ (totG R N P inc ok).X i) (hx : x ∈ (totT R N P inc ok).X (N - (i + 1))) :
    totPairing R N P B (i + 1) ((totG R N P inc ok).D i y) x =
      ((N - i : ℤ).negOnePow : ℤ) •
        totPairing R N P B i y ((totT R N P inc ok).D (N - (i + 1)) x) := by
  set ε : ℤ := ((N - i : ℤ).negOnePow : ℤ) with hε
  -- membership in components
  have hxm : ∀ j l, inc j l → x j l ∈ laurentTerm R N (P.deg j) (N - (i + 1) - j) :=
    fun j l h => (hx j l).1 h
  have hx0 : ∀ j l, ¬ inc j l → x j l = 0 := fun j l h => (hx j l).2 h
  have hym : ∀ j l, inc j l → y (-j) l ∈ laurentTerm R N (P.dual.deg (-j)) (i - -j) :=
    fun j l h => (hy (-j) l).1 (by simpa using h)
  have hy0 : ∀ j l, ¬ inc j l → y (-j) l = 0 := fun j l h => (hy (-j) l).2 (by simpa using h)
  -- expand the dual differential, dropping the slot condition
  have hL : ∀ j l, laurentPairing (N - (i + 1) - j).toNat (x j l)
      ((totG R N P inc ok).D i y (-j) l) =
      laurentPairing (N - (i + 1) - j).toNat (x j l) ((constSys (Fin (N + 1)) R).d (y (-j) l)) +
        ε • ∑ l' ∈ range (P.rank (j + 1)), laurentPairing (N - i - (j + 1)).toNat
          (mulCochain (P.mat (j + 1) l' l) (x j l)) (y (-(j + 1)) l') := by
    intro j l
    change laurentPairing _ (x j l) (totD P.dual (fun j l => inc (-j) l) (fun _ => 1)
      (((N : ℤ) - i).negOnePow) y (-j) l) = _
    rw [totD_apply]
    by_cases hjl : inc j l
    · rw [if_pos (by simpa using hjl), laurentPairing_add_right', laurentPairing_zsmul_right,
        laurentPairing_zsmul_right, Units.val_one, one_smul, laurentPairing_sum_right]
      congr 2
      rw [show P.dual.rank (-j - 1) = P.rank (j + 1) by simp [PolyData.dual_rank]; ring_nf]
      refine sum_congr rfl fun l' _ => ?_
      rw [PolyData.dual_mat, ← laurentPairing_mulCochain,
        show (N : ℤ) - (i + 1) - j = N - i - (j + 1) by ring, show 1 - -j = j + 1 by ring,
        show -j - 1 = -(j + 1) by ring]
    · rw [hx0 j l hjl, laurentPairing_zero_left, laurentPairing_zero_left]
      simp [laurentPairing_zero_left, mulCochain_zero]
  -- expand the primal differential, dropping the slot condition
  have hR : ∀ j l, laurentPairing (N - i - j).toNat ((totT R N P inc ok).D (N - (i + 1)) x j l)
      (y (-j) l) =
      laurentPairing (N - i - j).toNat ((j.negOnePow : ℤ) • (constSys (Fin (N + 1)) R).d (x j l))
        (y (-j) l) +
        ∑ l' ∈ range (P.rank (j - 1)), laurentPairing (N - i - j).toNat
          (mulCochain (P.mat j l l') (x (j - 1) l')) (y (-j) l) := by
    intro j l
    change laurentPairing _ (totD P inc (fun j => j.negOnePow) 1 x j l) (y (-j) l) = _
    rw [totD_apply]
    by_cases hjl : inc j l
    · rw [if_pos hjl, laurentPairing_add_left, laurentPairing_zsmul_left, Units.val_one,
        one_smul, laurentPairing_sum_left]
    · rw [if_neg hjl, hy0 j l hjl, laurentPairing_zero_right, laurentPairing_zero_right]
      simp [laurentPairing_zero_right]
  rw [totPairing_apply, totPairing_apply]
  simp_rw [hL, hR]
  simp only [sum_add_distrib, smul_add, smul_sum]
  congr 1
  · -- vertical parts, termwise
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    by_cases hjl : inc j l
    · have := slotPairing_chain (P.deg j) (P.dual.deg (-j)) j i (y (-j) l) (x j l)
        (hym j l hjl) (hxm j l hjl)
      rw [Units.val_one, one_smul] at this
      rw [this]
    · rw [hx0 j l hjl, hy0 j l hjl]
      simp [laurentPairing_zero_right, map_zero]
  · -- horizontal parts: shift the column index
    set h : ℤ → R := fun j => ∑ l ∈ range (P.rank j), ∑ l' ∈ range (P.rank (j + 1)),
      ε • laurentPairing (N - i - (j + 1)).toNat (mulCochain (P.mat (j + 1) l' l) (x j l))
        (y (-(j + 1)) l') with hh
    have hsupp : ∀ j, h j ≠ 0 → j ∈ B ∧ j + 1 ∈ B := by
      intro j hne
      obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨l', -, hl'⟩ := exists_ne_zero_of_sum_ne_zero hl
      refine ⟨hB j l ?_, hB (j + 1) l' ?_⟩
      · by_contra hc
        rw [hx0 j l hc, mulCochain_zero, laurentPairing_zero_left, smul_zero] at hl'
        exact hl' rfl
      · by_contra hc
        rw [show -(j + 1) = -(j + 1) from rfl, hy0 (j + 1) l' hc, laurentPairing_zero_right,
          smul_zero] at hl'
        exact hl' rfl
    change ∑ j ∈ B, h j = _
    rw [← sum_shift_one B h hsupp]
    refine sum_congr rfl fun j _ => ?_
    simp only [hh, show j - 1 + 1 = j by ring]
    rw [sum_comm]

variable (R N) in
/-- **The total trace chain map** `totG ⟶ dualCx totT N`. -/
def totTraceMap (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) (B : Finset ℤ)
    (hB : ∀ j l, inc j l → j ∈ B) :
    (totG R N P inc ok).complex ⟶ dualCx (totT R N P inc ok).complex N :=
  GradedCx.toDualCx (totG R N P inc ok) (totT R N P inc ok) N (totPairing R N P B)
    (fun i y x hy hx => totPairing_chain P ok B hB i y x hy hx)

lemma totTraceMap_apply (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc)
    (B : Finset ℤ) (hB : ∀ j l, inc j l → j ∈ B) (k : ℤ) (y : (totG R N P inc ok).X k)
    (x : (totT R N P inc ok).X (N - k)) :
    ((totTraceMap R N P inc ok B hB).f k).hom y x =
      ∑ j ∈ B, ∑ l ∈ range (P.rank j), laurentPairing (N - k - j).toNat (x.1 j l) (y.1 (-j) l) :=
  totPairing_apply P B k y.1 x.1

end ArithCoh.PNSerre
