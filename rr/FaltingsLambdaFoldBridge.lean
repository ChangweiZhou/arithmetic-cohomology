import FaltingsLambdaFoldSystem
import FaltingsImageInsertionDensity
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration

/-! # The fold step as a Theorem-1 insertion isometry, given GAGA (follow-up 37)

Items (1)–(4) of rr/FaltingsLambdaFoldSystem.lean, for ONE insertion step
`0 → O(E−P) → O(E) → O(E)[P] → 0`.

* **`GagaAt d E H0 H1`** (items (1), (2), the only GAGA input): two linear equivalences
  `H⁰ ≃ L(E)` (MDol chart functions) and `H¹ ≃ Ω(E)^∨`. `FoldGagaComparison` is the family of
  these along all divisors of a fold path.
* The **analytic five-term sequence** of any `InsertionData` at `(D, P)`:
  `L(D−P) →incL L(D) →lead ℂ →(· res) Ω(D−P)^∨ →incΩ^∨ Ω(D)^∨ → 0`, exact in both jump cases
  (`anSeq_*`), and its five-term determinant insertion `anIns` (the SAME construction
  `imageFiveTermInsertion` that defines the algebraic `complexPointCohomologyInsertion`).
* **`isoAt_of_anIns`** (the computational core of (3)): if the analytic insertion multiplies the
  coordinate metrics `a · |coord|` on `λ(D)` and `b · |coord|` on `λ(D − P)` by the fibre weight
  `κ D P`, then Theorem 1 (iii) `IsoAt D P a b` holds. Proved in both jump cases by explicit
  adapted frames (`imageFiveTerm_adapted`), the exterior pairing `⋀(V^∨) × ⋀V → ℂ` (Serre side) and
  two determinant expansions.
* **`gagaStep_isoAt`** (items (3), (4) ⇒ (iii)): for an ABSTRACT algebraic five-term sequence
  (the algebraic point sequence is an instance) with norms satisfying the algebraic insertion
  isometry (ii) (which the fold has by construction, `pointUpNormWithCoordinate_isometry`), GAGA
  comparisons at both ends, the four map squares and the fibre matching, the transported scalars
  `μ = N(χ⁻¹ refGen)` satisfy `IsoAt`.
* **`foldGaga_eq_system`**: along a fold chain where every step carries this data, the transported
  scalars equal the Theorem-1 system `ν` (normalised at `0`).

## What (3), (4) need beyond (1), (2) — exactly
Bare linear equivalences carry no metric content (rescaling `e0` rescales `μ`). Besides `GagaAt`
at both ends of a step, the proof uses (`GagaStepData`):
* (3a) a linear iso `eQ : H⁰(O(E)[P]) ≃ ℂ` (the leading-coefficient coordinate of the fibre);
* (3b) the four squares `e0 ∘ incl⁰ = incL ∘ e0'`, `eQ ∘ restr = lead ∘ e0`,
  `e1' ∘ δ = (· res) ∘ eQ`, `e1 ∘ incl¹ = incΩ^∨ ∘ e1'` (naturality of GAGA/Serre for the
  point sequence, matching the Ext connecting map with the residue);
* (4) `κ_fold(eQ⁻¹ 1) = xSigmaFibreWeight G E P`, i.e. the fold's Green fibre core gives the fibre
  element of leading coefficient `1` the analytic weight.
Given these, NO further input is needed: the determinant computation (both jump cases) is proved.
(3b) and (4) are not consequences of the existence of (1), (2); they are properties of the specific
GAGA maps, which are not constructed in the tree.
-/

noncomputable section
set_option autoImplicit false

open Module
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction (imageRowDeterminantScalar
  imageRowDeterminantScalar_smul imageFiveTermInsertion_basis)

namespace ArithCoh.Theta.LambdaLine.FoldBridge

/-! ## Adapted frames of exact rows -/

section Adapted

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/-- The adapted frame of an exact row: injected frame of `A`, then lifts of the frame of `C`. -/
def adaptedBasis (E : ExactRow ℂ A B C) (a : Basis (Fin (finrank ℂ A)) ℂ A)
    (c : Basis (Fin (finrank ℂ C)) ℂ C) (s : E.Section) :
    Basis (Fin (finrank ℂ B)) ℂ B :=
  ((orderedSumBasis a c).map (E.split s)).reindex (finCongr (rowFinrank E s))

theorem adaptedBasis_apply (E : ExactRow ℂ A B C) (a : Basis (Fin (finrank ℂ A)) ℂ A)
    (c : Basis (Fin (finrank ℂ C)) ℂ C) (s : E.Section) :
    ⇑(adaptedBasis E a c s) =
      Fin.append (E.i ∘ a) (s.1 ∘ c) ∘ Fin.cast (rowFinrank E s).symm := by
  funext k
  obtain ⟨k', rfl⟩ : ∃ k', k = Fin.cast (rowFinrank E s) k' := ⟨Fin.cast (rowFinrank E s).symm k,
    by simp⟩
  simp only [adaptedBasis, Basis.reindex_apply, finCongr_symm, finCongr_apply,
    Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  induction k' using Fin.addCases with
  | left i => rw [rowAdaptedBasis_left, Fin.append_left]; rfl
  | right j => rw [rowAdaptedBasis_right, Fin.append_right]; rfl

/-- The row coordinate of an adapted frame is `1`. -/
theorem rowScalar_adapted (E : ExactRow ℂ A B C) (a : Basis (Fin (finrank ℂ A)) ℂ A)
    (c : Basis (Fin (finrank ℂ C)) ℂ C) (s : E.Section) :
    imageRowDeterminantScalar E a (adaptedBasis E a c s) c = 1 := by
  unfold imageRowDeterminantScalar
  have h := rowExterior_topDetVector E a c s
  rw [topDetVector_finrank, topDetVector_finrank] at h
  rw [h, ← topDetVector_reindex_finCongr _ (rowFinrank E s), topDetVector_finrank]
  exact detCoordinate_detVector _

end Adapted

section FiveTerm

variable {A₀ B₀ Q A₁ B₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
  (hf : Function.Injective f) (h₀ : Function.Exact f q)
  (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h) (hh : Function.Surjective h)

/-- **The five-term insertion on adapted frames**: no scalar at all. -/
theorem imageFiveTerm_adapted
    (bA₀ : Basis (Fin (finrank ℂ A₀)) ℂ A₀)
    (bU : Basis (Fin (finrank ℂ (LinearMap.range q))) ℂ (LinearMap.range q))
    (bV : Basis (Fin (finrank ℂ (LinearMap.range δ))) ℂ (LinearMap.range δ))
    (bB₁ : Basis (Fin (finrank ℂ B₁)) ℂ B₁)
    (s₁ : (firstImageRow f q hf h₀).Section) (s₂ : (middleImageRow q δ hQ).Section)
    (s₃ : (lastImageRow δ h h₁ hh).Section) :
    imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
        (detLineVector bA₀ (adaptedBasis (lastImageRow δ h h₁ hh) bV bB₁ s₃) ⊗ₜ[ℂ]
          detVector (adaptedBasis (middleImageRow q δ hQ) bU bV s₂)) =
      detLineVector (adaptedBasis (firstImageRow f q hf h₀) bA₀ bU s₁) bB₁ := by
  rw [imageFiveTermInsertion_basis f q δ h hf h₀ hQ h₁ hh bA₀ _ _ _ bB₁ bU bV,
    rowScalar_adapted, rowScalar_adapted, rowScalar_adapted, mul_one, div_one, one_smul]

end FiveTerm

/-! ## Determinant lemmas -/

section Det

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Pairing of a dual frame with a family is the frame determinant (Serre side). -/
theorem det_dualBasis_pairing {n N : ℕ} (c : Basis (Fin n) ℂ V) (h : n = N) (w : Fin n → V) :
    Matrix.det (Matrix.of fun i j : Fin N =>
      (c.dualBasis.reindex (finCongr h)) j (w (Fin.cast h.symm i))) = c.det w := by
  subst h
  rw [Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply]

/-- Change of dual frame in the pairing determinant. -/
theorem pairing_det_change {N : ℕ} (β ξ : Basis (Fin N) ℂ (Module.Dual ℂ V)) (u : Fin N → V) :
    β.det ξ * Matrix.det (Matrix.of fun i j => β j (u i)) =
      Matrix.det (Matrix.of fun i j => ξ j (u i)) := by
  have hc := congrArg (fun x => exteriorPower.pairingDual ℂ V N x (exteriorPower.ιMulti ℂ N u))
    (detVector_change β ξ)
  simp only [detVector, map_smul, LinearMap.smul_apply, exteriorPower.pairingDual_ιMulti_ιMulti,
    smul_eq_mul] at hc
  exact hc.symm

private theorem cast_self_eq {n : ℕ} (e : n = n) : (Fin.cast e : Fin n → Fin n) = id :=
  funext fun _ => Fin.ext rfl

/-- `snoc` versus `cons` (a cyclic permutation): equal absolute determinants. -/
theorem norm_det_append_single {n k N : ℕ} (b : Basis (Fin N) ℂ V) (h : n + k = N) (hk : k = 1)
    (v : Fin n → V) (y : Fin k → V) (x : V) (hy : ∀ j, y j = x) (h' : N = n + 1) :
    ‖b.det (Fin.append v y ∘ Fin.cast h.symm)‖ = ‖b.det (Fin.cons x v ∘ Fin.cast h')‖ := by
  subst hk
  subst h
  rw [cast_self_eq, Function.comp_id, Function.comp_id, Fin.append_right_eq_snoc, hy 0]
  have hs : (Fin.snoc v x : Fin (n + 1) → V) = Fin.cons x v ∘ finRotate (n + 1) := by
    funext i
    rw [Fin.snoc_eq_cons_rotate]
    rfl
  rw [hs, AlternatingMap.map_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (finRotate (n + 1))) with hσ | hσ <;>
    rw [hσ] <;> simp

/-- An empty right block. -/
theorem det_append_zero {n k N : ℕ} (b : Basis (Fin N) ℂ V) (h : n + k = N) (hk : k = 0)
    (v : Fin n → V) (y : Fin k → V) (h' : N = n) :
    b.det (Fin.append v y ∘ Fin.cast h.symm) = b.det (v ∘ Fin.cast h') := by
  subst hk
  rw [Fin.append_right_nil v y rfl]
  congr 1

/-- The block determinant of the residue step (Ω-jump case). -/
theorem det_block_cons {n k p N : ℕ} (r : Module.Dual ℂ V) (u₀ : ℂ)
    (φ : Fin p → Module.Dual ℂ V) (ω₀ : V) (x : Fin n → V)
    (hk : k = 1) (hp : p = n) (h1 : k + p = N) (h2 : N = n + 1)
    (hr0 : r ω₀ = 1) (hrx : ∀ i, r (x i) = 0)
    (hφ : ∀ j i, φ j (x i) = if Fin.cast hp j = i then 1 else 0)
    (y : Fin k → Module.Dual ℂ V) (hy : ∀ j, y j = u₀ • r) :
    Matrix.det (Matrix.of fun i j : Fin N =>
      (Fin.append y φ ∘ Fin.cast h1.symm) j ((Fin.cons ω₀ x ∘ Fin.cast h2) i)) = u₀ := by
  subst hk hp h2
  have hy' : y = Fin.cons (u₀ • r) Fin.elim0 := by
    funext j
    rw [hy, Subsingleton.elim j 0]
    rfl
  subst hy'
  have happ : Fin.append (Fin.cons (u₀ • r) Fin.elim0) φ ∘ Fin.cast h1.symm =
      Fin.cons (u₀ • r) φ := (Fin.cons_eq_append (u₀ • r) φ).symm
  rw [happ, cast_self_eq, Function.comp_id, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin p, (Matrix.of fun i j : Fin (p + 1) =>
      (Fin.cons (u₀ • r) φ : Fin (p + 1) → Module.Dual ℂ V) j
        ((Fin.cons ω₀ x : Fin (p + 1) → V) i)) i.succ 0 = 0 := by
    intro i
    simp [hrx]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hm : (Matrix.of fun i j : Fin (p + 1) =>
      (Fin.cons (u₀ • r) φ : Fin (p + 1) → Module.Dual ℂ V) j
        ((Fin.cons ω₀ x : Fin (p + 1) → V) i)).submatrix (Fin.succAbove 0) Fin.succ = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, Fin.cons_succ, hφ,
      Fin.cast_eq_self, Matrix.one_apply]
    by_cases hij : j = i
    · simp [hij]
    · simp [hij, Ne.symm hij]
  rw [hm]
  simp [hr0]

/-- A frame of the line `ℂ` consisting of `1`. -/
def oneBasis : Basis (Fin (finrank ℂ ℂ)) ℂ ℂ :=
  (Basis.singleton (Fin 1) ℂ).reindex (finCongr (Module.finrank_self ℂ).symm)

@[simp] theorem oneBasis_apply (i : Fin (finrank ℂ ℂ)) : oneBasis i = 1 := by
  simp [oneBasis]

theorem oneBasis_det_const (v : Fin (finrank ℂ ℂ) → ℂ) (u : ℂ) (hv : ∀ i, v i = u) :
    oneBasis.det v = u := by
  have hv' : v = fun _ => u • (1 : ℂ) := funext fun i => by rw [hv, smul_eq_mul, mul_one]
  have h1 : (fun _ : Fin (finrank ℂ ℂ) => u • (1 : ℂ)) = fun i => u • oneBasis i := by
    funext i; rw [oneBasis_apply]
  have hm : oneBasis.det (fun i => u • oneBasis i) = (∏ _i, u) • oneBasis.det oneBasis :=
    oneBasis.det.toMultilinearMap.map_smul_univ (fun _ => u) oneBasis
  rw [hv', h1, hm, Basis.det_self, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Module.finrank_self, pow_one, smul_eq_mul, mul_one]

theorem fin_eq_of_eq_one {n : ℕ} (hn : n = 1) (i j : Fin n) : i = j :=
  Fin.ext (by have := i.2; have := j.2; omega)

end Det

/-! ## The analytic five-term sequence of insertion data -/

end ArithCoh.Theta.LambdaLine.FoldBridge

namespace ArithCoh.Theta.LambdaLine.InsertionData

open ArithCoh.Theta.LambdaLine.FoldBridge

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] (d : ArithCoh.Theta.LambdaLine.InsertionData X AL AΩ)


theorem dualRank (E : X →₀ ℤ) :
    finrank ℂ (Module.Dual ℂ (d.Ω E)) = finrank ℂ (d.Ω E) :=
  Subspace.dual_finrank_eq

/-- The dual frame of `finBasis (Ω E)`: under Serre duality it is `∧ finBasis (Ω E)`. -/
def refDual (E : X →₀ ℤ) : Basis (Fin (finrank ℂ (Module.Dual ℂ (d.Ω E)))) ℂ
    (Module.Dual ℂ (d.Ω E)) :=
  (finBasis ℂ (d.Ω E)).dualBasis.reindex (finCongr (d.dualRank E).symm)

/-- The reference generator of `λ(E) = Λ L(E) ⊗ (Λ Ω(E)^∨)^∨ = Λ L(E) ⊗ Λ Ω(E)`, of metric
`1` for the coordinate metric `|det| · |det|` (in `finBasis`) of Theorem 1. -/
def refGen (E : X →₀ ℤ) : CohomologyLine (d.L E) (Module.Dual ℂ (d.Ω E)) :=
  detLineVector (finBasis ℂ (d.L E)) (d.refDual E)

/-- The coordinate along `refGen`. -/
def anCoord (E : X →₀ ℤ) : CohomologyLine (d.L E) (Module.Dual ℂ (d.Ω E)) ≃ₗ[ℂ] ℂ :=
  detLineCoordinate (finBasis ℂ (d.L E)) (d.refDual E)

/-- The analytic connecting map `c ↦ c · res`. -/
def anDelta (D : X →₀ ℤ) (P : X) : ℂ →ₗ[ℂ] Module.Dual ℂ (d.Ω (subPt D P)) :=
  LinearMap.toSpanSingleton ℂ _ (d.res D P)

theorem anSeq_exact₀ (D : X →₀ ℤ) (P : X) : Function.Exact (d.incL D P) (d.lead D P) :=
  LinearMap.exact_iff.mpr (d.lead_ker D P).symm

theorem anDelta_eq_zero {D : X →₀ ℤ} {P : X} (hr : d.res D P = 0) : d.anDelta D P = 0 := by
  ext c
  simp [anDelta, hr]

theorem anDelta_injective {D : X →₀ ℤ} {P : X} (hr : d.res D P ≠ 0) :
    Function.Injective (d.anDelta D P) := by
  intro c c' hcc
  have : (c - c') • d.res D P = 0 := by
    rw [sub_smul]
    simpa [anDelta, sub_eq_zero] using hcc
  rcases smul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h hr

theorem lead_surjective {D : X →₀ ℤ} {P : X} (hl : d.lead D P ≠ 0) :
    Function.Surjective (d.lead D P) := by
  obtain ⟨f₀, hf₀⟩ := exists_eq_one hl
  exact fun c => ⟨c • f₀, by rw [map_smul, hf₀, smul_eq_mul, mul_one]⟩

theorem anSeq_exactQ (D : X →₀ ℤ) (P : X) : Function.Exact (d.lead D P) (d.anDelta D P) := by
  apply LinearMap.exact_iff.mpr
  rcases d.jump D P with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [d.anDelta_eq_zero hr, LinearMap.ker_zero, LinearMap.range_eq_top.2 (d.lead_surjective hl)]
  · rw [hl, LinearMap.range_zero, LinearMap.ker_eq_bot.2 (d.anDelta_injective hr)]

theorem anSeq_exact₁ (D : X →₀ ℤ) (P : X) :
    Function.Exact (d.anDelta D P) (d.incΩ D P).dualMap := by
  apply LinearMap.exact_iff.mpr
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, d.res_ker,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  ext φ
  simp only [LinearMap.mem_range, anDelta, LinearMap.toSpanSingleton_apply]
  constructor
  · rintro ⟨ψ, rfl⟩
    refine ⟨ψ 1, ?_⟩
    ext ω
    simp only [LinearMap.smul_apply, LinearMap.dualMap_apply, smul_eq_mul]
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · rintro ⟨c, rfl⟩
    refine ⟨c • LinearMap.id, ?_⟩
    ext ω
    simp

theorem anSeq_surj (D : X →₀ ℤ) (P : X) : Function.Surjective (d.incΩ D P).dualMap :=
  LinearMap.dualMap_surjective_of_injective (d.incΩ_inj D P)

/-- **The analytic insertion**: the five-term determinant insertion of the analytic sequence
(the same construction as the algebraic `complexPointCohomologyInsertion`). -/
def anIns (D : X →₀ ℤ) (P : X) :
    (CohomologyLine (d.L (subPt D P)) (Module.Dual ℂ (d.Ω (subPt D P))) ⊗[ℂ] TopExterior ℂ) ≃ₗ[ℂ]
      CohomologyLine (d.L D) (Module.Dual ℂ (d.Ω D)) :=
  imageFiveTermInsertion (d.incL D P) (d.lead D P) (d.anDelta D P) (d.incΩ D P).dualMap
    (d.incL_inj D P) (d.anSeq_exact₀ D P) (d.anSeq_exactQ D P) (d.anSeq_exact₁ D P)
    (d.anSeq_surj D P)

theorem anCoord_detLineVector (E : X →₀ ℤ) (b : Basis (Fin (finrank ℂ (d.L E))) ℂ (d.L E))
    (β : Basis (Fin (finrank ℂ (Module.Dual ℂ (d.Ω E)))) ℂ (Module.Dual ℂ (d.Ω E))) :
    d.anCoord E (detLineVector b β) = (finBasis ℂ (d.L E)).det b * β.det (d.refDual E) := by
  simp [anCoord, detLineVector]

set_option maxHeartbeats 1000000 in
/-- **The computational core of (3).** If the analytic insertion multiplies the coordinate metrics
`a · |coord_D|` and `b · |coord_{D−P}|` by the fibre weight, Theorem 1 (iii) holds at `(D, P)`. -/
theorem isoAt_of_anIns (D : X →₀ ℤ) (P : X) (a b : ℝ)
    (H : ∀ t z, a * ‖d.anCoord D (d.anIns D P (t ⊗ₜ[ℂ] z))‖ =
      b * ‖d.anCoord (subPt D P) t‖ * ‖detCoordinate oneBasis z‖ * d.κ D P) :
    d.IsoAt D P a b := by
  rw [d.isoAt_iff]
  -- frames and sections
  let R1 := firstImageRow (d.incL D P) (d.lead D P) (d.incL_inj D P) (d.anSeq_exact₀ D P)
  let R2 := middleImageRow (d.lead D P) (d.anDelta D P) (d.anSeq_exactQ D P)
  let R3 := lastImageRow (d.anDelta D P) (d.incΩ D P).dualMap (d.anSeq_exact₁ D P)
    (d.anSeq_surj D P)
  let s₁ := R1.chooseSection
  let s₂ := R2.chooseSection
  let s₃ := R3.chooseSection
  let bA₀ := finBasis ℂ (d.L (subPt D P))
  let bU := finBasis ℂ (LinearMap.range (d.lead D P))
  let bV := finBasis ℂ (LinearMap.range (d.anDelta D P))
  let bB₀ := adaptedBasis R1 bA₀ bU s₁
  let bQ := adaptedBasis R2 bU bV s₂
  let bA₁ := adaptedBasis R3 bV (d.refDual D) s₃
  have hG := imageFiveTerm_adapted (d.incL D P) (d.lead D P) (d.anDelta D P) (d.incΩ D P).dualMap
    (d.incL_inj D P) (d.anSeq_exact₀ D P) (d.anSeq_exactQ D P) (d.anSeq_exact₁ D P)
    (d.anSeq_surj D P) bA₀ bU bV (d.refDual D) s₁ s₂ s₃
  have H0 := H (detLineVector bA₀ bA₁) (detVector bQ)
  change a * ‖d.anCoord D (imageFiveTermInsertion _ _ _ _ _ _ _ _ _ _)‖ = _ at H0
  rw [hG, anCoord_detLineVector, anCoord_detLineVector, Basis.det_self, mul_one,
    detCoordinate_apply_detVector, Basis.det_self, one_mul] at H0
  -- lift properties of the sections
  have hs₁ : ∀ u, d.lead D P (s₁.1 u) = u := fun u => by
    have := LinearMap.congr_fun s₁.2 u
    exact congrArg Subtype.val this
  have hs₂ : ∀ v, d.anDelta D P (s₂.1 v) = v := fun v => by
    have := LinearMap.congr_fun s₂.2 v
    exact congrArg Subtype.val this
  have hs₃ : ∀ ψ x, s₃.1 ψ (d.incΩ D P x) = ψ x := fun ψ x => by
    have := LinearMap.congr_fun s₃.2 ψ
    exact LinearMap.congr_fun this x
  have hB₀ := adaptedBasis_apply R1 bA₀ bU s₁
  have hQ := adaptedBasis_apply R2 bU bV s₂
  have hA₁ := adaptedBasis_apply R3 bV (d.refDual D) s₃
  have hdetB₀ : (finBasis ℂ (d.L D)).det bB₀ ≠ 0 := ((finBasis ℂ (d.L D)).isUnit_det bB₀).ne_zero
  rcases d.jump D P with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · -- L-jump
    have hU : finrank ℂ (LinearMap.range (d.lead D P)) = 1 := by
      rw [LinearMap.range_eq_top.2 (d.lead_surjective hl), finrank_top, Module.finrank_self]
    have hV : finrank ℂ (LinearMap.range (d.anDelta D P)) = 0 := by
      rw [d.anDelta_eq_zero hr, LinearMap.range_zero, finrank_bot]
    have hLr := finrank_eq_succ_of_ker (d.incL_inj D P) (d.lead_ker D P) hl
    let eΩ := LinearEquiv.ofBijective (d.incΩ D P) (d.incΩ_bijective_of_lJump hr)
    have hΩr : finrank ℂ (d.Ω D) = finrank ℂ (d.Ω (subPt D P)) := eΩ.finrank_eq
    let i₀ : Fin (finrank ℂ (LinearMap.range (d.lead D P))) := Fin.cast hU.symm 0
    set f₀ := s₁.1 (bU i₀) with hf₀
    set u₀ : ℂ := (bU i₀ : ℂ) with hu₀
    have hlead : d.lead D P f₀ = u₀ := hs₁ _
    have hu₀ne : u₀ ≠ 0 := by
      intro h0
      exact bU.ne_zero i₀ (Subtype.ext h0)
    -- the L-volume
    have hX : ‖(finBasis ℂ (d.L D)).det bB₀‖ =
        volAbs (Fin.cons f₀ (d.incL D P ∘ bA₀) : Fin (finrank ℂ (d.L (subPt D P)) + 1) → d.L D) := by
      rw [volAbs, dif_pos hLr.symm, hB₀]
      refine norm_det_append_single _ (rowFinrank R1 s₁) hU _ _ f₀ (fun j => ?_) hLr
      simp only [Function.comp_apply]
      rw [fin_eq_of_eq_one hU j i₀]
    -- the fibre coordinate
    have hbU : ∀ j, bU j = bU i₀ := fun j => by rw [fin_eq_of_eq_one hU j i₀]
    have hz : oneBasis.det bQ = u₀ := by
      refine oneBasis_det_const _ _ fun k => ?_
      rw [hQ, Fin.append_right_nil _ _ hV]
      simp only [Function.comp_apply]
      rw [hbU]
      rfl
    -- the Ω-volume
    let w' : Fin (finrank ℂ (d.Ω (subPt D P))) → d.Ω (subPt D P) :=
      fun i => d.incΩ D P (finBasis ℂ (d.Ω D) (Fin.cast hΩr.symm i))
    have hPD := pairing_det_change bA₁ (d.refDual (subPt D P)) (w' ∘ Fin.cast (d.dualRank _))
    have hK1 : Matrix.det (Matrix.of fun i j =>
        d.refDual (subPt D P) j ((w' ∘ Fin.cast (d.dualRank _)) i)) =
          (finBasis ℂ (d.Ω (subPt D P))).det w' :=
      det_dualBasis_pairing (finBasis ℂ (d.Ω (subPt D P))) (d.dualRank _).symm w'
    have hone : Matrix.det (Matrix.of fun i j =>
        bA₁ j ((w' ∘ Fin.cast (d.dualRank _)) i)) = 1 := by
      have hm : (Matrix.of fun i j => bA₁ j ((w' ∘ Fin.cast (d.dualRank _)) i)) = 1 := by
        ext i j
        rw [hA₁, Fin.append_left_nil _ _ hV]
        simp only [Function.comp_apply, Matrix.of_apply, w', hs₃, refDual, Basis.reindex_apply,
          Basis.dualBasis_apply_self, Matrix.one_apply, finCongr_symm, finCongr_apply]
        simp [Fin.ext_iff]
      rw [hm, Matrix.det_one]
    rw [hone, mul_one, hK1] at hPD
    have hY : ‖(finBasis ℂ (d.Ω (subPt D P))).det w'‖ =
        volAbs (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) := by
      rw [volAbs, dif_pos hΩr]
      rfl
    rw [hX, hz, hPD, hY] at H0
    have hiso := ((d.isoAt_iff D P (d.insFactor D P * b) b).2 rfl).1 hl _ _ (⇑bA₀) f₀
      (⇑(finBasis ℂ (d.Ω D)))
    rw [volAbs_finBasis, volAbs_finBasis, mul_one, mul_one, hlead] at hiso
    have hXne : volAbs (Fin.cons f₀ (d.incL D P ∘ bA₀) :
        Fin (finrank ℂ (d.L (subPt D P)) + 1) → d.L D) ≠ 0 := by
      rw [← hX]
      exact norm_ne_zero_iff.2 hdetB₀
    apply mul_right_cancel₀ hXne
    rw [H0, hiso]
    ring
  · -- Ω-jump
    have hU : finrank ℂ (LinearMap.range (d.lead D P)) = 0 := by
      rw [hl, LinearMap.range_zero, finrank_bot]
    have hV : finrank ℂ (LinearMap.range (d.anDelta D P)) = 1 := by
      rw [LinearMap.finrank_range_of_inj (d.anDelta_injective hr), Module.finrank_self]
    have hΩr := finrank_eq_succ_of_ker (d.incΩ_inj D P) (d.res_ker D P) hr
    let eL := LinearEquiv.ofBijective (d.incL D P) (d.incL_bijective_of_omegaJump hl)
    have hLr : finrank ℂ (d.L (subPt D P)) = finrank ℂ (d.L D) := eL.finrank_eq
    let i₀ : Fin (finrank ℂ (LinearMap.range (d.anDelta D P))) := Fin.cast hV.symm 0
    set u₀ : ℂ := s₂.1 (bV i₀) with hu₀
    have hδ : u₀ • d.res D P = (bV i₀ : Module.Dual ℂ (d.Ω (subPt D P))) := by
      have := hs₂ (bV i₀)
      simpa [anDelta] using this
    obtain ⟨ω₀, hω₀⟩ := exists_eq_one hr
    have hX : (finBasis ℂ (d.L D)).det bB₀ =
        (finBasis ℂ (d.L D)).det ((d.incL D P ∘ bA₀) ∘ Fin.cast hLr.symm) := by
      rw [hB₀]
      exact det_append_zero _ (rowFinrank R1 s₁) hU _ _ hLr.symm
    have hXv : ‖(finBasis ℂ (d.L D)).det bB₀‖ = volAbs (d.incL D P ∘ bA₀) := by
      rw [hX, volAbs, dif_pos hLr]
    have hbV : ∀ j, bV j = bV i₀ := fun j => by rw [fin_eq_of_eq_one hV j i₀]
    have hz : oneBasis.det bQ = u₀ := by
      refine oneBasis_det_const _ _ fun k => ?_
      rw [hQ, Fin.append_left_nil _ _ hU]
      simp only [Function.comp_apply]
      rw [hbV]
    let c : Fin (finrank ℂ (Module.Dual ℂ (d.Ω (subPt D P)))) → d.Ω (subPt D P) :=
      (Fin.cons ω₀ (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) :
        Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt D P)) ∘
          Fin.cast ((d.dualRank _).trans hΩr)
    have hPD := pairing_det_change bA₁ (d.refDual (subPt D P)) c
    have hblock : Matrix.det (Matrix.of fun i j => bA₁ j (c i)) = u₀ := by
      rw [hA₁]
      refine det_block_cons (d.res D P) u₀ (s₃.1 ∘ d.refDual D) ω₀
        (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) hV (d.dualRank D) (rowFinrank R3 s₃)
        ((d.dualRank _).trans hΩr) hω₀ (fun i => ?_) (fun j i => ?_) (R3.i ∘ bV) (fun j => ?_)
      · have hm : d.incΩ D P (finBasis ℂ (d.Ω D) i) ∈ LinearMap.ker (d.res D P) := by
          rw [← d.res_ker]
          exact ⟨_, rfl⟩
        exact hm
      · simp only [Function.comp_apply, hs₃, refDual, Basis.reindex_apply, finCongr_symm,
          finCongr_apply, Basis.dualBasis_apply_self]
        exact if_congr eq_comm rfl rfl
      · simp only [Function.comp_apply]
        rw [fin_eq_of_eq_one hV j i₀]
        exact hδ.symm
    have hK1 : Matrix.det (Matrix.of fun i j => d.refDual (subPt D P) j (c i)) =
        (finBasis ℂ (d.Ω (subPt D P))).det
          ((Fin.cons ω₀ (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) :
            Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt D P)) ∘ Fin.cast hΩr.symm.symm) :=
      det_dualBasis_pairing (finBasis ℂ (d.Ω (subPt D P))) (d.dualRank _).symm
        ((Fin.cons ω₀ (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) :
          Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt D P)) ∘ Fin.cast hΩr.symm.symm)
    rw [hblock, hK1] at hPD
    have hY : ‖bA₁.det (d.refDual (subPt D P))‖ * ‖u₀‖ =
        volAbs (Fin.cons ω₀ (d.incΩ D P ∘ finBasis ℂ (d.Ω D)) :
          Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt D P)) := by
      rw [← norm_mul, hPD, volAbs, dif_pos hΩr.symm]
    rw [hXv, hz] at H0
    have hiso := ((d.isoAt_iff D P (d.insFactor D P * b) b).2 rfl).2 hr _ _ (⇑bA₀)
      (⇑(finBasis ℂ (d.Ω D))) ω₀
    rw [volAbs_finBasis, volAbs_finBasis, mul_one, mul_one, hω₀, norm_one, mul_one] at hiso
    have hXne : volAbs (d.incL D P ∘ bA₀) ≠ 0 := by
      rw [← hXv]
      exact norm_ne_zero_iff.2 hdetB₀
    apply mul_right_cancel₀ hXne
    rw [H0, ← hiso, ← hY]
    ring

/-! ## Items (1), (2): `GagaAt`, `FoldGagaComparison`; items (3), (4) ⇒ (iii) -/

/-- **Items (1), (2) at one divisor `E`**: GAGA in degree `0` (`H⁰(X_w, O(E)) ≃ L(E)`, MDol's chart
functions) and GAGA + Serre in degree `1` (`H¹(X_w, O(E)) ≃ Ω(E)^∨`). -/
structure GagaAt (E : X →₀ ℤ) (H0 H1 : Type*) [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] where
  e0 : H0 ≃ₗ[ℂ] d.L E
  e1 : H1 ≃ₗ[ℂ] Module.Dual ℂ (d.Ω E)

variable {d}

/-- The induced identification of determinant lines `λ_alg(E) ≃ Λ L(E) ⊗ (Λ Ω(E)^∨)^∨`. -/
def GagaAt.chi {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] (c : d.GagaAt E H0 H1) :
    CohomologyLine H0 H1 ≃ₗ[ℂ] CohomologyLine (d.L E) (Module.Dual ℂ (d.Ω E)) :=
  cohomologyExteriorTransport c.e0 c.e1

/-- The scalar of an algebraic λ-norm read through the comparison: the norm of the element
corresponding to `∧ finBasis L(E) ⊗ ∧ finBasis Ω(E)`. -/
def GagaAt.scalar {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] (c : d.GagaAt E H0 H1)
    (N : CohomologyLine H0 H1 → ℝ) : ℝ :=
  N (c.chi.symm (d.refGen E))

theorem GagaAt.norm_eq {E : X →₀ ℤ} {H0 H1 : Type*} [AddCommGroup H0] [Module ℂ H0]
    [AddCommGroup H1] [Module ℂ H1] (c : d.GagaAt E H0 H1)
    {N : CohomologyLine H0 H1 → ℝ} (hN : ∀ (z : ℂ) x, N (z • x) = ‖z‖ * N x)
    (t : CohomologyLine (d.L E) (Module.Dual ℂ (d.Ω E))) :
    N (c.chi.symm t) = ‖d.anCoord E t‖ * c.scalar N := by
  have ht : t = d.anCoord E t • d.refGen E := (detLineVector_reconstruct _ _ t).symm
  conv_lhs => rw [ht]
  rw [LinearEquiv.map_smul, hN]
  rfl

variable (d)

/-- **Items (3a), (3b)** for one insertion step: the fibre coordinate `eQ : H⁰(O(E)[P]) ≃ ℂ` and
naturality of the GAGA/Serre comparisons for the point sequence (the algebraic connecting map goes
to `c ↦ c · res`). -/
structure GagaStepData (D : X →₀ ℤ) (P : X) {A₀ B₀ Q A₁ B₁ : Type*}
    [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup B₀] [Module ℂ B₀]
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup A₁] [Module ℂ A₁]
    [AddCommGroup B₁] [Module ℂ B₁]
    (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
    (cU : d.GagaAt D B₀ B₁) (cL : d.GagaAt (subPt D P) A₀ A₁) where
  eQ : Q ≃ₗ[ℂ] ℂ
  sf : cU.e0.toLinearMap.comp f = (d.incL D P).comp cL.e0.toLinearMap
  sq : eQ.toLinearMap.comp q = (d.lead D P).comp cU.e0.toLinearMap
  sδ : cL.e1.toLinearMap.comp δ = (d.anDelta D P).comp eQ.toLinearMap
  sh : cU.e1.toLinearMap.comp h = (d.incΩ D P).dualMap.comp cL.e1.toLinearMap

section Step

variable {A₀ B₀ Q A₁ B₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
  (hf : Function.Injective f) (h₀ : Function.Exact f q)
  (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h) (hh : Function.Surjective h)

/-- **Each fold step is a Theorem-1 insertion isometry, given GAGA.** For an algebraic five-term
point sequence with its determinant insertion `imageFiveTermInsertion` (for the actual point sequence
this IS `complexPointCohomologyInsertion`), norms `Nup`, `Nlow` related by the algebraic insertion
isometry (ii) with fibre norm `κQ` (which the fold satisfies by construction), GAGA comparisons at
both ends (items 1, 2), the step data (3) and the fibre matching (4), the transported scalars satisfy
Theorem 1 (iii). -/
theorem gagaStep_isoAt (D : X →₀ ℤ) (P : X) (cU : d.GagaAt D B₀ B₁)
    (cL : d.GagaAt (subPt D P) A₀ A₁) (S : d.GagaStepData D P f q δ h cU cL)
    {Nup : CohomologyLine B₀ B₁ → ℝ} {Nlow : CohomologyLine A₀ A₁ → ℝ}
    {κQ : TopExterior Q → ℝ}
    (hNup : ∀ (z : ℂ) x, Nup (z • x) = ‖z‖ * Nup x)
    (hNlow : ∀ (z : ℂ) x, Nlow (z • x) = ‖z‖ * Nlow x)
    (hκ : ∀ (z : ℂ) x, κQ (z • x) = ‖z‖ * κQ x)
    (hii : ∀ y z, Nup (imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh (y ⊗ₜ[ℂ] z)) =
      Nlow y * κQ z)
    (h4 : κQ ((topExteriorTransport S.eQ).symm (detVector oneBasis)) = d.κ D P) :
    d.IsoAt D P (cU.scalar Nup) (cL.scalar Nlow) := by
  apply d.isoAt_of_anIns
  intro t z
  have hnat := imageFiveTermInsertion_naturality f q δ h (d.incL D P) (d.lead D P)
    (d.anDelta D P) (d.incΩ D P).dualMap hf h₀ hQ h₁ hh (d.incL_inj D P) (d.anSeq_exact₀ D P)
    (d.anSeq_exactQ D P) (d.anSeq_exact₁ D P) (d.anSeq_surj D P) cL.e0 cU.e0 S.eQ cL.e1 cU.e1
    S.sf S.sq S.sδ S.sh
  have key : cU.chi.symm (d.anIns D P (t ⊗ₜ[ℂ] z)) =
      imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
        (cL.chi.symm t ⊗ₜ[ℂ] (topExteriorTransport S.eQ).symm z) := by
    have e := LinearEquiv.congr_fun hnat
      (cL.chi.symm t ⊗ₜ[ℂ] (topExteriorTransport S.eQ).symm z)
    simp only [GagaAt.chi, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.apply_symm_apply] at e ⊢
    rw [LinearEquiv.symm_apply_eq]
    exact e.symm
  have hz : κQ ((topExteriorTransport S.eQ).symm z) =
      ‖detCoordinate oneBasis z‖ * d.κ D P := by
    have hz' : z = detCoordinate oneBasis z • detVector oneBasis :=
      (detVector_reconstruct oneBasis z).symm
    conv_lhs => rw [hz']
    rw [LinearEquiv.map_smul, hκ, h4]
  have h1 := cU.norm_eq hNup (d.anIns D P (t ⊗ₜ[ℂ] z))
  rw [key, hii, cL.norm_eq hNlow, hz] at h1
  rw [mul_comm (cU.scalar Nup), ← h1]
  ring

end Step

/-- **`FoldGagaComparison`**: items (1), (2) at every divisor `E` of a fold path, for the algebraic
cohomology families `H0 E`, `H1 E` (for the fold: `H^i(X_w, O(E))`). -/
structure FoldGagaComparison (H0 H1 : (X →₀ ℤ) → Type*) [∀ E, AddCommGroup (H0 E)]
    [∀ E, Module ℂ (H0 E)] [∀ E, AddCommGroup (H1 E)] [∀ E, Module ℂ (H1 E)] where
  gaga : ∀ E, d.GagaAt E (H0 E) (H1 E)

variable {d}

/-- The transported scalars of a family of algebraic λ-norms. -/
def FoldGagaComparison.mu {H0 H1 : (X →₀ ℤ) → Type*} [∀ E, AddCommGroup (H0 E)]
    [∀ E, Module ℂ (H0 E)] [∀ E, AddCommGroup (H1 E)] [∀ E, Module ℂ (H1 E)]
    (c : d.FoldGagaComparison H0 H1) (N : ∀ E, CohomologyLine (H0 E) (H1 E) → ℝ) :
    (X →₀ ℤ) → ℝ :=
  fun E => (c.gaga E).scalar (N E)

/-- **Fold = Theorem-1 system.** If every step of the fold chain reaching `D` is an insertion step
for which `gagaStep_isoAt` applies (so (iii) holds for the transported scalars), then the transported
fold scalar at `D` equals the Theorem-1 system `ν` normalised by `μ 0 = ν 0`. -/
theorem FoldGagaComparison.eq_system {H0 H1 : (X →₀ ℤ) → Type*} [∀ E, AddCommGroup (H0 E)]
    [∀ E, Module ℂ (H0 E)] [∀ E, AddCommGroup (H1 E)] [∀ E, Module ℂ (H1 E)]
    (c : d.FoldGagaComparison H0 H1) (N : ∀ E, CohomologyLine (H0 E) (H1 E) → ℝ)
    {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (h0 : c.mu N 0 = ν 0) {D : X →₀ ℤ}
    (hD : d.FoldReach (c.mu N) D) : c.mu N D = ν D :=
  hD.eq hν h0

/-- Positive coefficient of the fold: inserting the ordered points `ps` one at a time. -/
theorem FoldGagaComparison.eq_system_up_list {H0 H1 : (X →₀ ℤ) → Type*}
    [∀ E, AddCommGroup (H0 E)] [∀ E, Module ℂ (H0 E)] [∀ E, AddCommGroup (H1 E)]
    [∀ E, Module ℂ (H1 E)]
    (c : d.FoldGagaComparison H0 H1) (N : ∀ E, CohomologyLine (H0 E) (H1 E) → ℝ)
    {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (h0 : c.mu N 0 = ν 0) (ps : List X)
    (D : X →₀ ℤ) (hreach : d.FoldReach (c.mu N) (D - pointsDivisor ps))
    (hsteps : d.ChainIso (c.mu N) D ps) : c.mu N D = ν D :=
  (FoldReach.up_list ps D hreach hsteps).eq hν h0

end ArithCoh.Theta.LambdaLine.InsertionData

#print axioms ArithCoh.Theta.LambdaLine.InsertionData.isoAt_of_anIns
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.gagaStep_isoAt
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldGagaComparison.eq_system
#print axioms ArithCoh.Theta.LambdaLine.InsertionData.FoldGagaComparison.eq_system_up_list
