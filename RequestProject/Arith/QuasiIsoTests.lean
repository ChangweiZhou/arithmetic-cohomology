module

public import RequestProject.Arith.QuasiIsoDuality
public import RequestProject.Geometry.P1Cohomology

/-!
# Round 4A regression tests: representative independence (part VIII.A)

1. The identity is a quasi-isomorphism and induces the identity on compact cohomology.
2. A nontrivial change of basis `[ℤ² --diag(2,0)--> ℤ²] ≅ [ℤ² --!![2,-2;2,-2]--> ℤ²]`.
3. Adding/removing a contractible summand `[A --1--> A]` is a chain-homotopy equivalence
   (`contractibleSummandEquiv`), for an arbitrary two-term complex.
4. The torsion example `[ℤ --n--> ℤ]` plus the contractible summand `[ℤ --1--> ℤ]`.
5. Degree-1 torsion is preserved, as part of an isomorphism of extensions.
6. The Round-2 deformation retract of the ℙ¹ Čech complex onto `P_n` is a chain-homotopy
   equivalence, hence induces compact-cone equivalences between the finite model and the
   (infinite-rank) Čech complex.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh.QuasiIsoTests

/-! ### 1. Identity -/

example {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1) :
    IsQuasiIso (TwoTermHom.id d) := isQuasiIso_id d

example {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)
    (w : H1cmp (d.restrictScalars ℤ)) :
    compactConeEquiv1 (TwoTermHom.id d) (isQuasiIso_id d) w = w := by
  rw [compactConeEquiv1_id]; rfl

/-! ### 2. A nontrivial change of basis -/

/-- `dP = diag(2, 0)` on `ℤ²`. -/
abbrev dBasisP : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' !![2, 0; 0, 0]

/-- `dQ = A · dP · B⁻¹ = !![2,-2;2,-2]` with `A = !![1,0;1,1]`, `B = !![1,1;0,1]`. -/
abbrev dBasisQ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' !![2, -2; 2, -2]

lemma toLin'_bijective_of_inv {A B : Matrix (Fin 2) (Fin 2) ℤ} (h₁ : B * A = 1) (h₂ : A * B = 1) :
    Function.Bijective (Matrix.toLin' A) := by
  refine ⟨Function.LeftInverse.injective (g := Matrix.toLin' B) fun v => ?_,
    Function.RightInverse.surjective (g := Matrix.toLin' B) fun v => ?_⟩
  · rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h₁, Matrix.toLin'_one]; rfl
  · rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, h₂, Matrix.toLin'_one]; rfl

/-- The change of basis `(B, A)` as a chain map `[dP] → [dQ]`. -/
def basisChange : TwoTermHom dBasisP dBasisQ where
  f0 := Matrix.toLin' !![1, 1; 0, 1]
  f1 := Matrix.toLin' !![1, 0; 1, 1]
  comm := by
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem basisChange_isQuasiIso : IsQuasiIso basisChange :=
  isQuasiIso_of_bijective _
    (toLin'_bijective_of_inv (B := !![1, -1; 0, 1])
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    (toLin'_bijective_of_inv (B := !![1, 0; -1, 1])
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl))

/-- The change of basis induces `H^i_cmp` equivalences in all degrees. -/
example : Function.Bijective basisChange.cmp0 ∧ Function.Bijective basisChange.cmp1 ∧
    Function.Bijective basisChange.cmp2 :=
  compactCone_equiv_of_quasiIso basisChange basisChange_isQuasiIso

/-- The torsion `T = ℤ/2` of `coker diag(2,0)` is carried isomorphically onto the torsion of the
other model, compatibly with `H¹_cmp → T`. -/
example (w : H1cmp (dBasisP.restrictScalars ℤ)) :
    h1Proj _ (compactConeEquiv1 basisChange basisChange_isQuasiIso w) =
      torEquiv basisChange basisChange_isQuasiIso (h1Proj _ w) :=
  h1Proj_compactConeEquiv1 _ _ w

/-- The duality square (D2) for the change of basis. -/
example [TopologicalSpace (Fin 2 → ℤ)] [DiscreteTopology (Fin 2 → ℤ)]
    (χ : ContChar (H1cmp (dBasisQ.restrictScalars ℤ))) :
    compactCone_pontryagin_duality_h1 ℤ dBasisP (dualCompactConeEquiv1 basisChange_isQuasiIso χ) =
      revH1Map ℤ basisChange.f0 basisChange.f1 basisChange.comm
        (compactCone_pontryagin_duality_h1 ℤ dBasisQ χ) :=
  (compactCone_duality_quasiIso_natural ℤ basisChange_isQuasiIso).1 χ

/-! ### 3. Adding/removing a contractible summand -/

section Contractible

variable {R : Type*} [CommRing R] {P0 P1 A : Type*} [AddCommGroup P0] [AddCommGroup P1]
  [AddCommGroup A] [Module R P0] [Module R P1] [Module R A] (d : P0 →ₗ[R] P1)

/-- `P ⊕ [A --1--> A]`. -/
abbrev withContractible (A : Type*) [AddCommGroup A] [Module R A] :
    P0 × A →ₗ[R] P1 × A :=
  d.prodMap LinearMap.id

/-- The inclusion `P → P ⊕ [A --1--> A]`. -/
def contractibleIncl : TwoTermHom d (withContractible d A) where
  f0 := LinearMap.inl R P0 A
  f1 := LinearMap.inl R P1 A
  comm := by ext p <;> simp

/-- The projection `P ⊕ [A --1--> A] → P`. -/
def contractibleProj : TwoTermHom (withContractible d A) d where
  f0 := LinearMap.fst R P0 A
  f1 := LinearMap.fst R P1 A
  comm := by ext p <;> simp

/-- `proj ∘ incl = id`, as a (zero) homotopy. -/
def contractibleHomInv :
    TwoTermHomotopy ((contractibleProj (A := A) d).comp (contractibleIncl d)) (TwoTermHom.id d) where
  h := 0
  h0 := by
    refine LinearMap.ext fun p => ?_
    simp [contractibleIncl, contractibleProj, TwoTermHom.comp, TwoTermHom.id]
  h1 := by
    refine LinearMap.ext fun p => ?_
    simp [contractibleIncl, contractibleProj, TwoTermHom.comp, TwoTermHom.id]

/-- `incl ∘ proj ≃ id` via `h(q, a) = (0, -a)`. -/
def contractibleInvHom :
    TwoTermHomotopy ((contractibleIncl (A := A) d).comp (contractibleProj d))
      (TwoTermHom.id (withContractible d A)) where
  h := -(LinearMap.inr R P0 A ∘ₗ LinearMap.snd R P1 A)
  h0 := by
    refine LinearMap.ext fun x => ?_
    simp [contractibleIncl, contractibleProj, TwoTermHom.comp, TwoTermHom.id, Prod.ext_iff]
  h1 := by
    refine LinearMap.ext fun x => ?_
    simp [contractibleIncl, contractibleProj, TwoTermHom.comp, TwoTermHom.id, Prod.ext_iff]

/-- **Adding/removing a contractible summand is a chain-homotopy equivalence.** -/
def contractibleSummandEquiv : TwoTermHomotopyEquiv d (withContractible d A) where
  hom := contractibleIncl d
  inv := contractibleProj d
  homInvId := contractibleHomInv d
  invHomId := contractibleInvHom d

/-- The inclusion of a contractible summand is a quasi-isomorphism. -/
theorem contractibleIncl_isQuasiIso : IsQuasiIso (contractibleIncl (A := A) d) :=
  (contractibleSummandEquiv (A := A) d).isQuasiIso

end Contractible

/-! ### 4. The torsion example `[ℤ --n--> ℤ] ⊕ [ℤ --1--> ℤ]` -/

/-- `[ℤ --n--> ℤ]`. -/
abbrev dTors (n : ℤ) : ℤ →ₗ[ℤ] ℤ := n • LinearMap.id

/-- The compact cohomology of `[ℤ --n--> ℤ]` is unchanged by adding `[ℤ --1--> ℤ]`. -/
example (n : ℤ) :
    Function.Bijective (contractibleIncl (A := ℤ) (dTors n)).cmp0 ∧
      Function.Bijective (contractibleIncl (A := ℤ) (dTors n)).cmp1 ∧
      Function.Bijective (contractibleIncl (A := ℤ) (dTors n)).cmp2 :=
  compactCone_equiv_of_quasiIso _ (contractibleIncl_isQuasiIso (dTors n))

/-! ### 5. Degree-1 torsion is preserved -/

/-- In the torsion example the degree-1 equivalence is an isomorphism of extensions
`0 → A_ℝ/A → H¹_cmp → T → 0`, and the finite torsion groups `T ≅ ℤ/n` of the two models are
identified by the map induced by the inclusion. -/
theorem torsion_preserved (n : ℤ) :
    (∀ t, compactConeEquiv1 _ (contractibleIncl_isQuasiIso (A := ℤ) (dTors n)) (h1Incl _ t) =
      h1Incl _ (kerTorusEquiv _ (contractibleIncl_isQuasiIso (A := ℤ) (dTors n)) t)) ∧
    (∀ w, h1Proj _ (compactConeEquiv1 _ (contractibleIncl_isQuasiIso (A := ℤ) (dTors n)) w) =
      torEquiv _ (contractibleIncl_isQuasiIso (A := ℤ) (dTors n)) (h1Proj _ w)) ∧
    Nat.card (torCoker ((dTors n).restrictScalars ℤ)) =
      Nat.card (torCoker ((withContractible (dTors n) ℤ).restrictScalars ℤ)) :=
  ⟨compactConeEquiv1_h1Incl _ _, h1Proj_compactConeEquiv1 _ _,
    Nat.card_congr (torEquiv _ (contractibleIncl_isQuasiIso (A := ℤ) (dTors n))).toEquiv⟩

/-! ### 6. The ℙ¹ deformation retract -/

section P1Retract

open ArithCoh.P1Cech

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- **The Round-2 deformation retract as a chain-homotopy equivalence** between the finite model
`P_n = [M^{(n+1)₊} --0--> M^{(-n-1)₊}]` and the two-chart Čech complex of `O(n) ⊗ M`. -/
def p1CechRetract (n : ℤ) : TwoTermHomotopyEquiv (PnD R M n) (cechD R M n) where
  hom := ⟨h0SectionC R M n, h1LiftC R M n, cechD_comp_h0SectionC n⟩
  inv := ⟨h0CoordC R M n, h1CoordC R M n, (h1CoordC_comp_cechD n).symm⟩
  homInvId :=
    { h := 0
      h0 := by
        rw [LinearMap.zero_comp, sub_eq_zero]
        exact LinearMap.ext (h0CoordC_h0SectionC n)
      h1 := by
        rw [LinearMap.comp_zero, sub_eq_zero]
        exact LinearMap.ext (h1CoordC_h1LiftC n) }
  invHomId :=
    { h := -homotopyC R M n
      h0 := by
        have h := homotopy_C0 (R := R) (M := M) n
        simp only [TwoTermHom.comp_f0, TwoTermHom.id_f0, LinearMap.neg_comp]
        rw [← h]; abel
      h1 := by
        have h := homotopy_C1 (R := R) (M := M) n
        simp only [TwoTermHom.comp_f1, TwoTermHom.id_f1, LinearMap.comp_neg]
        rw [← h]; abel }

/-- The finite model `P_n` and the full Čech complex have isomorphic compact cohomology, through
the maps induced by `ι`, with inverses induced by `π`. -/
example (n : ℤ) :
    Function.Bijective (p1CechRetract R M n).hom.cmp1 ∧
      Function.Bijective (p1CechRetract R M n).hom.cmp2 :=
  ⟨(compactConeEquivOfHomotopyEquiv (p1CechRetract R M n)).2.1,
    (compactConeEquivOfHomotopyEquiv (p1CechRetract R M n)).2.2.1⟩

end P1Retract

end ArithCoh.QuasiIsoTests
