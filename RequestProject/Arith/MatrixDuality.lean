module

public import RequestProject.Arith.TorsionDuality
public import RequestProject.Lattice.FiniteDuality

/-!
# Upgrade of the finite torsion duality for integer matrices (AC4, matrix form)

`FiniteDuality.compact_discrete_torsion_duality` proved only that, for a nonsingular square integer
matrix `A`, the character group of `coker A` and the group `coker Aᵀ` have the same order.  Here we
construct an actual group isomorphism

  `Hom(coker A, ℝ/ℤ) ≃+ coker Aᵀ`          (`matrix_torsion_character_equiv`),

obtained from the general AC4 isomorphism `torsion_character_equiv` (for `d = A` acting on
`ℤⁿ`, `coker A` is entirely torsion) and the identification `(ℤⁿ)^∨ ≃ ℤⁿ`, under which
`φ ↦ φ ∘ A` becomes `Aᵀ`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `(ℤⁿ)^∨ ≃ ℤⁿ`, `φ ↦ (φ(eᵢ))ᵢ`. -/
def dualPiEquiv : ((n → ℤ) →ₗ[ℤ] ℤ) ≃ₗ[ℤ] (n → ℤ) := ((Pi.basisFun ℤ n).constr ℤ).symm

lemma dualPiEquiv_apply (φ : (n → ℤ) →ₗ[ℤ] ℤ) (i : n) :
    dualPiEquiv φ i = φ (Pi.single i 1) := by
  have h := Module.Basis.constr_basis (Pi.basisFun ℤ n) ℤ (dualPiEquiv φ) i
  rw [dualPiEquiv, LinearEquiv.apply_symm_apply] at h
  show ((Pi.basisFun ℤ n).constr ℤ).symm φ i = _
  rw [← h, Pi.basisFun_apply]

/-- Under `(ℤⁿ)^∨ ≃ ℤⁿ`, precomposition with `A` is `Aᵀ`. -/
lemma dualPiEquiv_comp (A : Matrix n n ℤ) (φ : (n → ℤ) →ₗ[ℤ] ℤ) :
    dualPiEquiv (φ ∘ₗ A.mulVecLin) = A.transpose.mulVec (dualPiEquiv φ) := by
  ext i
  rw [dualPiEquiv_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hcol : A.mulVec (Pi.single i 1) = ∑ j, A j i • (Pi.single j 1 : n → ℤ) := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
  rw [hcol, map_sum]
  simp only [map_zsmul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    dualPiEquiv_apply]

/-- For a nonsingular square integer matrix, `coker (φ ↦ -(φ ∘ A)) ≃ coker Aᵀ`. -/
def zRevH1_matrix_equiv (A : Matrix n n ℤ) :
    zRevH1 A.mulVecLin ≃ₗ[ℤ] (n → ℤ) ⧸ LinearMap.range A.transpose.mulVecLin :=
  Submodule.Quotient.equiv _ _ dualPiEquiv (by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range, zRevD_apply]
    constructor
    · rintro ⟨_, ⟨φ, rfl⟩, rfl⟩
      refine ⟨-dualPiEquiv φ, ?_⟩
      simp only [LinearEquiv.coe_coe, map_neg]
      rw [dualPiEquiv_comp]
      rfl
    · rintro ⟨w, rfl⟩
      refine ⟨_, ⟨-dualPiEquiv.symm w, rfl⟩, ?_⟩
      simp only [LinearEquiv.coe_coe, LinearMap.neg_comp, neg_neg]
      rw [dualPiEquiv_comp, LinearEquiv.apply_symm_apply]
      rfl)

/-- For a nonsingular square integer matrix, the whole cokernel is torsion. -/
lemma torCoker_matrix_eq_top (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    torCoker A.mulVecLin = ⊤ := by
  obtain ⟨hfin, -, -⟩ := compact_discrete_torsion_duality A h
  haveI := Fintype.ofFinite ((n → ℤ) ⧸ LinearMap.range A.mulVecLin)
  rw [eq_top_iff]
  intro x _
  refine (mem_torsion_int_iff x).2 ⟨(Fintype.card ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) : ℤ),
    by exact_mod_cast Fintype.card_ne_zero, ?_⟩
  rw [natCast_zsmul]
  exact card_nsmul_eq_zero

/-- Characters of a submodule equal to `⊤` are characters of the ambient module. -/
def charTopEquiv {M : Type*} [AddCommGroup M] (S : Submodule ℤ M) (hS : S = ⊤) :
    (S →+ AddCircle (1 : ℝ)) ≃+ (M →+ AddCircle (1 : ℝ)) where
  toFun f := f.comp ⟨⟨fun m => ⟨m, hS ▸ Submodule.mem_top⟩, rfl⟩, fun _ _ => rfl⟩
  invFun g := g.comp S.subtype.toAddMonoidHom
  left_inv f := by ext; rfl
  right_inv g := by ext; rfl
  map_add' _ _ := rfl

/-- **AC4, matrix form (upgrade of `compact_discrete_torsion_duality`).** For a nonsingular
square integer matrix `A`, the character group of the finite group `coker A` is isomorphic, by an
explicit group isomorphism, to `coker Aᵀ`. -/
def matrix_torsion_character_equiv (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    (((n → ℤ) ⧸ LinearMap.range A.mulVecLin) →+ AddCircle (1 : ℝ)) ≃+
      (n → ℤ) ⧸ LinearMap.range A.transpose.mulVecLin :=
  (charTopEquiv _ (torCoker_matrix_eq_top A h)).symm.trans
    ((torsion_character_equiv A.mulVecLin (fun v w hvw => by
      have : A.mulVec (v - w) = 0 := by
        rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 hvw
      exact sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero h this))).trans
      (zRevH1_matrix_equiv A).toAddEquiv)

end ArithCoh
