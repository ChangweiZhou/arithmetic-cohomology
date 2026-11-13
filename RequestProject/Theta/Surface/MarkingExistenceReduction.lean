module

public import RequestProject.Theta.Surface.MarkingExistenceChain
public import RequestProject.Theta.Surface.MarkingExistenceFrobenius

/-!
# T6: the named research Props L1, L2, L3, L6 and the reduction (step L5)

THETA_PACKAGE_PLAN.md §"T6 route". `Λ = loopPeriods S` is the group of loop periods.

* `IsAreaMatrix S b K`: for a family `b : ι → (holForms S →ₗ[ℂ] ℂ)` and `K : Matrix ι ι ℤ`,
  (β) `⟨f, g⟩ = (i/2) · b(f) ⬝ K · conj b(g)` for every chart partition, and
  (α) `b(f) ⬝ K · b(g) = 0`. For a marking (`b = P`) this holds with `K = −J`.
* **L1** `LoopLatticeRank S`: `Λ` has a ℤ-basis indexed by `Fin (2 · genus S)`.
* **L2** `LoopAreaIntegral S`: for every such basis the area bivector exists and is integral and
  alternating: `∃ K, Kᵀ = −K ∧ IsAreaMatrix S b K`. (This is the Riemann bilinear relation for all
  loops; `K` is, up to sign, the inverse of the intersection matrix.)
* **L3** `LoopAreaUnimodular S`: every such `K` has unit determinant (Poincaré duality over ℤ).
* **L6** `PrimitiveEmbeddable S`: every primitive element of `Λ` is the period functional of an
  embedded C¹ loop.

Reduction (L5, proved here, with L4 = `Frobenius.exists_symplectic_congr`):
* `periodMarkingOfBasis`: from a basis, an integral alternating area matrix with unit
  determinant, and `ι ≃ κ ⊕ κ`, a `PeriodMarking`;
* `nonempty_periodMarking`: `card κ = genus S → L1 → L2 → L3 → Nonempty (PeriodMarking S κ)`;
* **`nonempty_nondegChainMarking`** (T6a): the same, giving `Nonempty (NondegChainMarking S κ)`
  on a nonempty preconnected `M`;
* `periodMarkingOfBasis_isPrimitive`: all its functionals are primitive in `Λ`;
* **`exists_symplecticMarking`** (T6): `card κ = genus S → L1 → L2 → L3 → L6 →
  ∃ m : SymplecticMarking S κ, GenusEqMarkingCard S m`.
-/

@[expose] public noncomputable section

open Set Complex Matrix
open scoped ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-! ### The Props -/

/-- `K` is the (integral) area bivector of the family `b`: (β) and (α) in the form
`⟨f, g⟩ = (i/2) · b(f) ⬝ K · conj b(g)` and `b(f) ⬝ K · b(g) = 0`. -/
def IsAreaMatrix {ι : Type*} [Fintype ι] (b : ι → holForms S →ₗ[ℂ] ℂ) (K : Matrix ι ι ℤ) :
    Prop :=
  (∀ (Q : ChartPartition S) (f g : holForms S), formInner S Q f g =
    (I / 2) * ((fun r => b r f) ⬝ᵥ (K.map (Int.castRingHom ℂ) *ᵥ fun s => conj (b s g)))) ∧
  ∀ f g : holForms S, (fun r => b r f) ⬝ᵥ (K.map (Int.castRingHom ℂ) *ᵥ fun s => b s g) = 0

/-- **L1**: the group of loop periods is free of rank `2 · genus S`. -/
def LoopLatticeRank : Prop :=
  Nonempty (Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S))

/-- **L2**: for every ℤ-basis of the loop-period group, the area bivector exists and is an
integral alternating matrix. -/
def LoopAreaIntegral : Prop :=
  ∀ b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S), ∃ K : Matrix _ _ ℤ,
    Kᵀ = -K ∧ IsAreaMatrix S (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K

/-- **L3**: the integral area bivector is unimodular. -/
def LoopAreaUnimodular : Prop :=
  ∀ (b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S)) (K : Matrix _ _ ℤ),
    Kᵀ = -K → IsAreaMatrix S (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K → IsUnit K.det

/-- `φ` is a primitive element of the loop-period group. -/
def IsPrimitiveLoopPeriod (φ : holForms S →ₗ[ℂ] ℂ) : Prop :=
  φ ∈ loopPeriods S ∧ φ ≠ 0 ∧ ∀ (n : ℤ) (ψ : holForms S →ₗ[ℂ] ℂ), ψ ∈ loopPeriods S →
    φ = n • ψ → IsUnit n

/-- **L6**: every primitive loop period is the period functional of an embedded C¹ loop. -/
def PrimitiveEmbeddable : Prop :=
  ∀ φ, IsPrimitiveLoopPeriod S φ → EmbeddedRealisable S φ

/-! ### Matrix algebra -/

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- Integer matrices cast to `ℂ` (rectangular). -/
abbrev castM {m n : Type*} (A : Matrix m n ℤ) : Matrix m n ℂ := A.map (Int.castRingHom ℂ)

theorem symplPair_eq_dotProduct (u v : κ ⊕ κ → ℂ) :
    symplPair u v = u ⬝ᵥ ((-J κ ℂ) *ᵥ v) := by
  rw [symplPair_eq_neg_dotProduct_J, neg_mulVec, dotProduct_neg]

theorem castM_negJ : castM (-J κ ℤ) = -J κ ℂ := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [J, h]

theorem pair_transform {R : Matrix (κ ⊕ κ) ι ℤ} {K : Matrix ι ι ℤ}
    (hRK : Rᵀ * (-J κ ℤ) * R = K) (u w : ι → ℂ) :
    (castM R *ᵥ u) ⬝ᵥ ((-J κ ℂ) *ᵥ (castM R *ᵥ w)) = u ⬝ᵥ (castM K *ᵥ w) := by
  have hc : (castM R)ᵀ * ((-J κ ℂ) * castM R) = castM K := by
    rw [← hRK]
    simp only [castM, Matrix.map_mul, transpose_map]
    rw [show (-J κ ℤ).map (Int.castRingHom ℂ) = -J κ ℂ from castM_negJ, Matrix.mul_assoc]
  rw [mulVec_mulVec, ← vecMul_transpose (castM R) u, dotProduct_mulVec, vecMul_vecMul, hc,
    ← dotProduct_mulVec]

theorem conj_castM_mulVec (R : Matrix (κ ⊕ κ) ι ℤ) (v : ι → ℂ) :
    (fun x => conj ((castM R *ᵥ v) x)) = castM R *ᵥ fun s => conj (v s) := by
  funext x
  simp [mulVec, dotProduct, castM, map_sum]

end Algebra

/-! ### The construction (step L5) -/

section Construction

variable {S}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type w} [Fintype κ] [DecidableEq κ]
variable (b : Module.Basis ι ℤ (loopPeriods S)) (K : Matrix ι ι ℤ)
  (T : Matrix ι (κ ⊕ κ) ℤ) (eι : ι ≃ κ ⊕ κ)

/-- The coefficient matrix `R = J Tᵀ K` of the new functionals. -/
def coeffR : Matrix (κ ⊕ κ) ι ℤ := J κ ℤ * Tᵀ * K

variable {K T}

theorem coeffR_mul (hT : Tᵀ * K * T = -J κ ℤ) : coeffR K T * T = 1 := by
  rw [coeffR, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, hT, Matrix.mul_neg,
    J_squared, neg_neg]

include eι in
theorem mul_coeffR (hT : Tᵀ * K * T = -J κ ℤ) : T * coeffR K T = 1 := by
  have h1 : (coeffR K T).submatrix eι (Equiv.refl ι) * T.submatrix (Equiv.refl ι) eι = 1 := by
    rw [Matrix.submatrix_mul_equiv, coeffR_mul hT, Matrix.submatrix_one_equiv]
  have h2 := mul_eq_one_comm.1 h1
  rwa [Matrix.submatrix_mul_equiv, Equiv.coe_refl, Matrix.submatrix_id_id] at h2

include eι in
theorem coeffR_area (hT : Tᵀ * K * T = -J κ ℤ) :
    (coeffR K T)ᵀ * (-J κ ℤ) * coeffR K T = K := by
  rw [← hT]
  have e : (coeffR K T)ᵀ * (Tᵀ * K * T) * coeffR K T =
      (T * coeffR K T)ᵀ * K * (T * coeffR K T) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [e, mul_coeffR eι hT, transpose_one, Matrix.one_mul, Matrix.mul_one]

variable (K T)

/-- The new functionals as elements of `Λ`. -/
def newPeriod (x : κ ⊕ κ) : loopPeriods S := ∑ r, coeffR K T x r • b r

theorem newPeriod_vec (f : holForms S) :
    (fun x => (newPeriod b K T x : holForms S →ₗ[ℂ] ℂ) f) =
      castM (coeffR K T) *ᵥ fun r => (b r : holForms S →ₗ[ℂ] ℂ) f := by
  funext x
  simp [newPeriod, mulVec, dotProduct, castM,
    LinearMap.coe_sum, Finset.sum_apply, zsmul_eq_mul]

include eι in
theorem basis_vec (hT : Tᵀ * K * T = -J κ ℤ) (f : holForms S) :
    (fun r => (b r : holForms S →ₗ[ℂ] ℂ) f) =
      castM T *ᵥ fun x => (newPeriod b K T x : holForms S →ₗ[ℂ] ℂ) f := by
  rw [newPeriod_vec, mulVec_mulVec, castM, castM, ← Matrix.map_mul, mul_coeffR eι hT,
    Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

/-- **Step L5.** A basis of `Λ` with an integral area bivector in symplectic normal form gives a
period marking. -/
def periodMarkingOfBasis (hK : IsAreaMatrix S (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K)
    (hT : Tᵀ * K * T = -J κ ℤ) : PeriodMarking S κ where
  P x := newPeriod b K T x
  mem x := (newPeriod b K T x).2
  holo_alt f g := by
    rw [symplPair_eq_dotProduct, newPeriod_vec, newPeriod_vec, pair_transform (coeffR_area eι hT)]
    exact hK.2 f g
  inner_eq Q f g := by
    rw [hK.1 Q f g, symplPair_eq_dotProduct, newPeriod_vec]
    have h := congrArg (fun v : κ ⊕ κ → ℂ => fun x => conj (v x)) (newPeriod_vec b K T g)
    simp only at h
    rw [h, conj_castM_mulVec, pair_transform (coeffR_area eι hT)]
  generates γ := by
    set φ : loopPeriods S := ⟨chainIntegral S γ, chainIntegral_mem_loopPeriods γ⟩
    refine ⟨fun x => ((fun r => b.repr φ r) ᵥ* T) x, fun f => ?_⟩
    have hφ : chainIntegral S γ f = ∑ r, (b.repr φ r : ℂ) * (b r : holForms S →ₗ[ℂ] ℂ) f := by
      have h := congrArg (fun ψ : loopPeriods S => (ψ : holForms S →ₗ[ℂ] ℂ) f) (b.sum_repr φ)
      simp only [AddSubmonoidClass.coe_finset_sum, AddSubgroupClass.coe_zsmul,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, zsmul_eq_mul] at h
      exact h.symm
    rw [hφ]
    change (fun r => (b.repr φ r : ℂ)) ⬝ᵥ (fun r => (b r : holForms S →ₗ[ℂ] ℂ) f) =
      (fun x => (((fun r => b.repr φ r) ᵥ* T) x : ℂ)) ⬝ᵥ
        (fun x => (newPeriod b K T x : holForms S →ₗ[ℂ] ℂ) f)
    have hcast : (fun x => (((fun r => b.repr φ r) ᵥ* T) x : ℂ)) =
        (fun r => (b.repr φ r : ℂ)) ᵥ* castM T := by
      funext x
      simp [vecMul, dotProduct, castM]
    rw [hcast, ← dotProduct_mulVec, ← basis_vec b K T eι hT]

/-- Every functional of `periodMarkingOfBasis` is primitive in `Λ`. -/
theorem periodMarkingOfBasis_isPrimitive
    (hK : IsAreaMatrix S (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K)
    (hT : Tᵀ * K * T = -J κ ℤ) (x : κ ⊕ κ) :
    IsPrimitiveLoopPeriod S ((periodMarkingOfBasis b K T eι hK hT).P x) := by
  have hrepr : ∀ s, b.repr (newPeriod b K T x) s = coeffR K T x s := fun s => by
    rw [newPeriod, b.repr_sum_self]
  have hdiag : ∑ s, coeffR K T x s * T s x = 1 := by
    have := congrFun (congrFun (coeffR_mul hT) x) x
    simpa [Matrix.mul_apply] using this
  refine ⟨(newPeriod b K T x).2, ?_, ?_⟩
  · intro h0
    have h0' : newPeriod b K T x = 0 := Subtype.ext h0
    have : ∑ s, coeffR K T x s * T s x = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [← hrepr, h0', map_zero, Finsupp.zero_apply, zero_mul]
    rw [hdiag] at this
    exact one_ne_zero this
  · intro n ψ hψ h
    set ψ' : loopPeriods S := ⟨ψ, hψ⟩
    have h' : newPeriod b K T x = n • ψ' := Subtype.ext h
    have hc : ∀ s, coeffR K T x s = n * b.repr ψ' s := fun s => by
      rw [← hrepr, h', map_zsmul, Finsupp.smul_apply, smul_eq_mul]
    have : n * ∑ s, b.repr ψ' s * T s x = 1 := by
      rw [← hdiag, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [hc, mul_assoc]
    exact IsUnit.of_mul_eq_one _ this

end Construction

/-! ### T6 from the Props -/

section Reduction

variable {S}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

theorem exists_basis_data (hκ : Fintype.card κ = genus S) (h1 : LoopLatticeRank S)
    (h2 : LoopAreaIntegral S) (h3 : LoopAreaUnimodular S) :
    ∃ (b : Module.Basis (Fin (2 * genus S)) ℤ (loopPeriods S)) (K : Matrix _ _ ℤ)
      (T : Matrix (Fin (2 * genus S)) (κ ⊕ κ) ℤ) (_ : Fin (2 * genus S) ≃ κ ⊕ κ),
      IsAreaMatrix S (fun r => (b r : holForms S →ₗ[ℂ] ℂ)) K ∧ Tᵀ * K * T = -J κ ℤ := by
  obtain ⟨b⟩ := h1
  obtain ⟨K, hKa, hK⟩ := h2 b
  have hdet := h3 b K hKa hK
  have eι : Fin (2 * genus S) ≃ κ ⊕ κ :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_sum, hκ]; ring)
  obtain ⟨T, hT⟩ := Frobenius.exists_symplectic_congr K hKa hdet eι
  exact ⟨b, K, T, eι, hK, hT⟩

/-- L1 ∧ L2 ∧ L3 give a period marking of rank `genus S`. -/
theorem nonempty_periodMarking (hκ : Fintype.card κ = genus S) (h1 : LoopLatticeRank S)
    (h2 : LoopAreaIntegral S) (h3 : LoopAreaUnimodular S) : Nonempty (PeriodMarking S κ) := by
  obtain ⟨b, K, T, eι, hK, hT⟩ := exists_basis_data hκ h1 h2 h3
  exact ⟨periodMarkingOfBasis b K T eι hK hT⟩

/-- **T6a.** L1 ∧ L2 ∧ L3 give a non-degenerate chain marking. -/
theorem nonempty_nondegChainMarking [PreconnectedSpace M] [Nonempty M]
    (hκ : Fintype.card κ = genus S) (h1 : LoopLatticeRank S) (h2 : LoopAreaIntegral S)
    (h3 : LoopAreaUnimodular S) : Nonempty (NondegChainMarking S κ) := by
  obtain ⟨p⟩ := nonempty_periodMarking hκ h1 h2 h3
  exact ⟨⟨p.toChainMarking, hκ⟩⟩

/-- **T6.** L1 ∧ L2 ∧ L3 ∧ L6 give a symplectic marking of rank `genus S`. -/
theorem exists_symplecticMarking (hκ : Fintype.card κ = genus S) (h1 : LoopLatticeRank S)
    (h2 : LoopAreaIntegral S) (h3 : LoopAreaUnimodular S) (h6 : PrimitiveEmbeddable S) :
    ∃ m : SymplecticMarking S κ, GenusEqMarkingCard S m := by
  obtain ⟨b, K, T, eι, hK, hT⟩ := exists_basis_data hκ h1 h2 h3
  let p := periodMarkingOfBasis b K T eι hK hT
  exact ⟨p.toSymplecticMarking fun x =>
    h6 _ (periodMarkingOfBasis_isPrimitive b K T eι hK hT x), hκ.symm⟩

end Reduction

end ArithCoh.Theta
