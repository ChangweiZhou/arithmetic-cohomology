import RequestProject.Deligne.RRIc2
import RequestProject.Deligne.RRPowNat

/-!
# Functoriality of `I c²`, (9.8.1) and Theorem 9.9(iii) in `E`

* `homInvEquiv_comp`, `homInvEquiv_eq`, `coev`, `coev_nat`, `evE`, `evalEquiv_eq`:
  `evalEquiv (x ⊗ g)` is computed by the coevaluation `c_X ∈ X ⊗ X^∨`.
* `evalEquiv_natY`, `evalEquiv_natX`: evaluation is natural in both arguments.
* `detMap`, `redMap`, **`ic2Map`**: `I c²` is functorial in `(λ(v), λ(det v))`.
* **`ic2Factor_nat`**: (9.8.1) is natural.
* **`rr12_nat`**: Theorem 9.9(iii) is natural. For `fE : λ(E) ≃ λ(E')` and
  `fD : λ(det E) ≃ λ(det E')` compatible with the (7.5.1) inputs,
  `(fE^{⊗12} ⊗ I c²(fE, fD)^{⊗12}) ≫ rr12 ν' = rr12 ν`.

General: any commutative ring, invertible modules. Stated as equalities of whole
equivalences.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  {X X' Y Y' : Type u} [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
  [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
  [Module.Invertible R X] [Module.Invertible R X']

theorem homInvEquiv_comp (f : Y →ₗ[R] Y') (g : X →ₗ[R] Y) :
    homInvEquiv X Y' (f ∘ₗ g) = f.rTensor _ (homInvEquiv X Y g) := by
  simp only [homInvEquiv, LinearEquiv.trans_apply, LinearEquiv.congrLeft, Invertible.rTensorEquiv,
    LinearMap.ringLmapEquivSelf]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.arrowCongrAddEquiv,
    LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearEquiv.refl_symm]
  exact LinearMap.rTensor_comp_apply _ _ _ _

theorem evalEquiv_natY (f : Y →ₗ[R] Y') (x : X) (g : X →ₗ[R] Y) :
    evalEquiv (x ⊗ₜ[R] (f ∘ₗ g)) = f (evalEquiv (x ⊗ₜ[R] g)) := by
  simp only [evalEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    homInvEquiv_comp]
  induction homInvEquiv X Y g using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  | tmul y φ => simp

/-- The contraction is natural: `⟨φ ∘ h⁻¹, h l⟩ = ⟨φ, l⟩`. -/
theorem coev_nat (h : X ≃ₗ[R] X') :
    TensorProduct.map h.toLinearMap h.symm.toLinearMap.dualMap
        (((TensorProduct.comm R X (Dual R X)).trans (Module.Invertible.linearEquiv R X)).symm 1) =
      ((TensorProduct.comm R X' (Dual R X')).trans (Module.Invertible.linearEquiv R X')).symm 1 := by
  rw [LinearEquiv.eq_symm_apply]
  conv_rhs => rw [← LinearEquiv.apply_symm_apply
    ((TensorProduct.comm R X (Dual R X)).trans (Module.Invertible.linearEquiv R X)) 1]
  induction ((TensorProduct.comm R X (Dual R X)).trans (Module.Invertible.linearEquiv R X)).symm 1
    using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul l φ =>
    simp [Module.Invertible.linearEquiv, contractLeft_apply]


/-- The coevaluation element `c_X ∈ X ⊗ X^∨`, `⟨c_X⟩ = 1`. -/
abbrev coev (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] [Module.Invertible R X] : X ⊗[R] Dual R X :=
  ((TensorProduct.comm R X (Dual R X)).trans (Module.Invertible.linearEquiv R X)).symm 1

theorem homInvEquiv_eq (g : X →ₗ[R] Y) : homInvEquiv X Y g = g.rTensor _ (coev R X) := by
  simp only [homInvEquiv, LinearEquiv.trans_apply, LinearEquiv.congrLeft, Invertible.rTensorEquiv,
    LinearMap.ringLmapEquivSelf]
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.arrowCongrAddEquiv,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply, LinearEquiv.refl_symm]
  rfl

/-- `l ⊗ φ ↦ φ(x) g(l)`. -/
def evE (x : X) (g : X →ₗ[R] Y) : X ⊗[R] Dual R X →ₗ[R] Y :=
  g ∘ₗ (TensorProduct.rid R X).toLinearMap ∘ₗ (LinearMap.applyₗ (R := R) x).lTensor X

theorem evalEquiv_eq (x : X) (g : X →ₗ[R] Y) : evalEquiv (x ⊗ₜ[R] g) = evE x g (coev R X) := by
  simp only [evalEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    homInvEquiv_eq]
  induction coev R X using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, tmul_add, hp, hq]
  | tmul l φ =>
    simp [evE, Module.Invertible.linearEquiv, contractLeft_apply]

omit [Module.Invertible R X] [Module.Invertible R X'] in
theorem evE_map (h : X ≃ₗ[R] X') (x : X) (g : X' →ₗ[R] Y) (c : X ⊗[R] Dual R X) :
    evE (h x) g (TensorProduct.map h.toLinearMap h.symm.toLinearMap.dualMap c) =
      evE x (g ∘ₗ h.toLinearMap) c := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul l φ => simp [evE]

theorem evalEquiv_natX (h : X ≃ₗ[R] X') (x : X) (g : X' →ₗ[R] Y) :
    evalEquiv (h x ⊗ₜ[R] g) = evalEquiv (x ⊗ₜ[R] (g ∘ₗ h.toLinearMap)) := by
  rw [evalEquiv_eq, evalEquiv_eq, ← show TensorProduct.map h.toLinearMap
    h.symm.toLinearMap.dualMap (coev R X) = coev R X' from coev_nat h, evE_map]


section Ic2Nat

variable {LE LE' LO LD LD' : Type u} [AddCommGroup LE] [Module R LE] [AddCommGroup LE'] [Module R LE']
  [AddCommGroup LO] [Module R LO] [AddCommGroup LD] [Module R LD] [AddCommGroup LD'] [Module R LD']
  [Module.Invertible R LE] [Module.Invertible R LE'] [Module.Invertible R LO]
  [Module.Invertible R LD] [Module.Invertible R LD'] (r : ℕ)

/-- `λ(det v − 𝒪)` is functorial in `λ(det v)`. -/
def detMap (fD : LD ≃ₗ[R] LD') : detLine R LO LD ≃ₗ[R] detLine R LO LD' :=
  LinearEquiv.arrowCongr (LinearEquiv.refl R LO) fD

/-- `λ(v − 𝒪^r)` is functorial in `λ(v)`. -/
def redMap (fE : LE ≃ₗ[R] LE') : redLine R LE LO r ≃ₗ[R] redLine R LE' LO r :=
  LinearEquiv.arrowCongr (LinearEquiv.refl R _) fE

/-- **Functoriality of `I c²`** in `(λ(v), λ(det v))`. -/
def ic2Map (fE : LE ≃ₗ[R] LE') (fD : LD ≃ₗ[R] LD') : ic2 R LE LO LD r ≃ₗ[R] ic2 R LE' LO LD' r :=
  LinearEquiv.arrowCongr (redMap r fE) (detMap fD)

omit [Module.Invertible R LD] [Module.Invertible R LD'] in
/-- **(9.8.1) is natural.** -/
theorem ic2Factor_nat (fE : LE ≃ₗ[R] LE') (fD : LD ≃ₗ[R] LD') :
    (TensorProduct.congr fE (ic2Map r fE fD)).trans (ic2Factor LE' LO LD' r) =
      (ic2Factor LE LO LD r).trans (TensorProduct.congr (LinearEquiv.refl R _) (detMap fD)) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro e k
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul, ic2Factor,
    LinearEquiv.refl_apply]
  have hw : (evalEquiv (R := R) (X := ⨂[R]^r LO) (Y := LE')).symm (fE e) =
      (redMap r fE).toLinearMap.lTensor _ ((evalEquiv (R := R) (X := ⨂[R]^r LO) (Y := LE)).symm e) := by
    rw [LinearEquiv.symm_apply_eq]
    conv_lhs => rw [← LinearEquiv.apply_symm_apply (evalEquiv (R := R) (X := ⨂[R]^r LO) (Y := LE)) e]
    induction (evalEquiv (R := R) (X := ⨂[R]^r LO) (Y := LE)).symm e using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p g =>
      rw [LinearMap.lTensor_tmul, show (redMap r fE).toLinearMap g = fE.toLinearMap ∘ₗ g from by
        ext; simp [redMap], evalEquiv_natY]
      rfl
  rw [hw]
  induction (evalEquiv (R := R) (X := ⨂[R]^r LO) (Y := LE)).symm e using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero, zero_tmul]
  | add p q hp hq => simp only [LinearMap.map_add, LinearEquiv.map_add, add_tmul, hp, hq]
  | tmul p g =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, LinearEquiv.coe_coe]
    congr 1
    rw [evalEquiv_natX,
      show (detMap fD) (evalEquiv (g ⊗ₜ[R] k)) = (detMap fD).toLinearMap (evalEquiv (g ⊗ₜ[R] k))
        from rfl, ← evalEquiv_natY]
    congr 2
    ext y
    simp [ic2Map, detMap, redMap]

variable {W P : Type u} [AddCommMonoid W] [Module R W] [AddCommMonoid P] [Module R P]

omit [Module.Invertible R LD] [Module.Invertible R LD'] in
/-- **Theorem 9.9(iii) is functorial in `E`**: for isomorphisms `fE : λ(E) ≃ λ(E')`,
`fD : λ(det E) ≃ λ(det E')` compatible with the (7.5.1) inputs (`hν`), `rr12` commutes with
`fE^{⊗12} ⊗ I c²(fE, fD)^{⊗12}`. -/
theorem rr12_nat (fE : LE ≃ₗ[R] LE') (fD : LD ≃ₗ[R] LD') (μ : ⨂[R]^12 LO ≃ₗ[R] W)
    (ν : detLine R LO LD ⊗[R] detLine R LO LD ≃ₗ[R] P)
    (ν' : detLine R LO LD' ⊗[R] detLine R LO LD' ≃ₗ[R] P)
    (hν : (TensorProduct.congr (detMap fD) (detMap fD)).trans ν' = ν) :
    (TensorProduct.congr (powCongr 12 fE) (powCongr 12 (ic2Map r fE fD))).trans (rr12 r μ ν') =
      rr12 r μ ν := by
  refine LinearEquiv.ext fun z => ?_
  obtain ⟨t, rfl⟩ := (powTensor LE (ic2 R LE LO LD r) 12).surjective z
  simp only [rr12, LinearEquiv.trans_apply]
  rw [← powTensor_nat, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h1 : powCongr 12 (ic2Factor LE' LO LD' r) (powCongr 12 (TensorProduct.congr fE (ic2Map r fE fD)) t) =
      powCongr 12 (TensorProduct.congr (LinearEquiv.refl R _) (detMap fD))
        (powCongr 12 (ic2Factor LE LO LD r) t) := by
    rw [← LinearEquiv.trans_apply, powCongr_trans, ic2Factor_nat, ← powCongr_trans,
      LinearEquiv.trans_apply]
  rw [h1, powTensor_nat, powCongr_refl]
  induction powTensor _ _ 12 (powCongr 12 (ic2Factor LE LO LD r) t) using
    TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | add p q hp hq => simp only [LinearEquiv.map_add, hp, hq]
  | tmul p q =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply]
    congr 1
    rw [cast_nat_apply, powDouble_nat]
    have h2 : ∀ y, powCongr 6 ν' (powCongr 6 (TensorProduct.congr (detMap fD) (detMap fD)) y) =
        powCongr 6 ν y := fun y => by
      rw [← LinearEquiv.trans_apply, powCongr_trans, hν]
    rw [h2]

end Ic2Nat

end ArithCoh.Deligne.RR
