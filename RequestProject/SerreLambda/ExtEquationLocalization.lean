module

public import RequestProject.SerreLambda.RegularSequenceHom
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Explicit coefficient change on the retained EquationTerm complex. The
equation order and signed differential remain unchanged. This is the concrete
finite-free input to localization of the actual resolution rows and generator. -/

@[expose] public section
noncomputable section

open CategoryTheory TensorProduct

namespace ArithCoh.SerreLambda

universe u
variable {B S : Type u} [CommRing B] [CommRing S]

/-- Coefficient change on exactly the existing recursive finite-free terms. -/
def equationTermCoeffMap (ρ : B →+* S) : ∀ n q,
    EquationTerm B n q →ₛₗ[ρ] EquationTerm S n q
  | 0, 0 =>
      { toFun := ρ
        map_add' := ρ.map_add
        map_smul' := fun r x => ρ.map_mul r x }
  | 0, _ + 1 => 0
  | n + 1, 0 => equationTermCoeffMap ρ n 0
  | n + 1, q + 1 =>
      { toFun := fun x => (equationTermCoeffMap ρ n (q + 1) x.1,
          equationTermCoeffMap ρ n q x.2)
        map_add' := fun x y => by
          exact Prod.ext ((equationTermCoeffMap ρ n (q + 1)).map_add x.1 y.1)
            ((equationTermCoeffMap ρ n q).map_add x.2 y.2)
        map_smul' := fun r x => by
          exact Prod.ext ((equationTermCoeffMap ρ n (q + 1)).map_smulₛₗ r x.1)
            ((equationTermCoeffMap ρ n q).map_smulₛₗ r x.2) }

/-- Coefficient change commutes with the original signed differential. -/
theorem equationTermCoeffMap_d (ρ : B →+* S) :
    ∀ {n} (f : Fin n → B) (q : ℕ) (x : EquationTerm B n (q + 1)),
      equationTermCoeffMap ρ n q (equationDifferential f q x) =
        equationDifferential (ρ ∘ f) q (equationTermCoeffMap ρ n (q + 1) x) := by
  intro n
  induction n with
  | zero => intro f q x; simp [equationTermCoeffMap, equationDifferential]
  | succ n ih =>
      intro f q x
      rcases x with ⟨x,y⟩
      cases q with
      | zero =>
          change equationTermCoeffMap ρ n 0
              (equationDifferential (fun i => f i.castSucc) 0 x + f (Fin.last n) • y) =
            equationDifferential (fun i => ρ (f i.castSucc)) 0
              (equationTermCoeffMap ρ n 1 x) +
                ρ (f (Fin.last n)) • equationTermCoeffMap ρ n 0 y
          rw [map_add, map_smulₛₗ, ih]
          rfl
      | succ q =>
          change (equationTermCoeffMap ρ n (q + 1)
              (equationDifferential (fun i => f i.castSucc) (q + 1) x +
                f (Fin.last n) • y),
              equationTermCoeffMap ρ n q (-equationDifferential (fun i => f i.castSucc) q y)) =
            (equationDifferential (fun i => ρ (f i.castSucc)) (q + 1)
                (equationTermCoeffMap ρ n (q + 2) x) +
              ρ (f (Fin.last n)) • equationTermCoeffMap ρ n (q + 1) y,
              -equationDifferential (fun i => ρ (f i.castSucc)) q
                (equationTermCoeffMap ρ n (q + 1) y))
          rw [map_add, map_smulₛₗ, map_neg, ih, ih]
          rfl

theorem equationTermCoeffMap_zero_coordinate (ρ : B →+* S) :
    ∀ n (x : EquationTerm B n 0),
      equationZeroEquiv S n (equationTermCoeffMap ρ n 0 x) = ρ (equationZeroEquiv B n x)
  | 0, _ => rfl
  | n + 1, x => equationTermCoeffMap_zero_coordinate ρ n x

/-- Localization keeps the same ordered recursive top vector. -/
theorem equationTermCoeffMap_top_generator (ρ : B →+* S) :
    ∀ n, equationTermCoeffMap ρ n n (equationTopGenerator B n) = equationTopGenerator S n
  | 0 => ρ.map_one
  | n + 1 => by
      rw [equationTopGenerator_succ, equationTopGenerator_succ]
      change (equationTermCoeffMap ρ n (n + 1) 0,
        equationTermCoeffMap ρ n n (equationTopGenerator B n)) = _
      rw [map_zero, equationTermCoeffMap_top_generator ρ n]

section ScalarExtension

variable (B S) [Algebra B S]

/-- The actual scalar extension of EquationTerm is the same recursive term
over the new coefficient ring. This is an equivalence, not just a rank count. -/
def equationTermBaseChange : ∀ n q,
    S ⊗[B] EquationTerm B n q ≃ₗ[S] EquationTerm S n q
  | 0, 0 => AlgebraTensorModule.rid B S S
  | 0, q + 1 => by
      letI := equationTerm_subsingleton B 0 (q + 1) (by omega)
      letI := equationTerm_subsingleton S 0 (q + 1) (by omega)
      exact LinearEquiv.ofSubsingleton _ _
  | n + 1, 0 => equationTermBaseChange n 0
  | n + 1, q + 1 =>
      (TensorProduct.prodRight B S S (EquationTerm B n (q + 1)) (EquationTerm B n q)).trans
        ((equationTermBaseChange n (q + 1)).prodCongr (equationTermBaseChange n q))

theorem equationTermBaseChange_tmul : ∀ n q (s : S) (x : EquationTerm B n q),
    equationTermBaseChange B S n q (s ⊗ₜ[B] x) =
      s • equationTermCoeffMap (algebraMap B S) n q x
  | 0, 0, s, x => by
      let b : B := x
      change b • s = s * algebraMap B S b
      rw [Algebra.smul_def, mul_comm]
  | 0, q + 1, _, _ => by
      letI := equationTerm_subsingleton S 0 (q + 1) (by omega)
      exact Subsingleton.elim _ _
  | n + 1, 0, s, x => equationTermBaseChange_tmul n 0 s x
  | n + 1, q + 1, s, x => by
      rcases x with ⟨x,y⟩
      change (equationTermBaseChange B S n (q + 1) (s ⊗ₜ[B] x),
        equationTermBaseChange B S n q (s ⊗ₜ[B] y)) = _
      rw [equationTermBaseChange_tmul, equationTermBaseChange_tmul]
      rfl

/-- The scalar-extension equivalences form a literal chain-map square. -/
theorem equationTermBaseChange_d {n : ℕ} (f : Fin n → B) (q : ℕ) :
    (equationTermBaseChange B S n q).toLinearMap.comp
        (AlgebraTensorModule.lTensor S S (equationDifferential f q)) =
      (equationDifferential ((algebraMap B S) ∘ f) q).comp
        (equationTermBaseChange B S n (q + 1)).toLinearMap := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgebraTensorModule.lTensor_tmul, equationTermBaseChange_tmul,
        map_smul, equationTermCoeffMap_d]
  | add z z' hz hz' => simpa only [map_add, hz, hz']

theorem equationTermBaseChange_top_generator (n : ℕ) :
    equationTermBaseChange B S n n ((1 : S) ⊗ₜ[B] equationTopGenerator B n) =
      equationTopGenerator S n := by
  rw [equationTermBaseChange_tmul, one_smul, equationTermCoeffMap_top_generator]

end ScalarExtension

/-- The same comparison in the actual extension-of-scalars functor used by Ext. -/
def equationTermExtendScalarsIso (ρ : B →+* S) (n q : ℕ) :
    (ModuleCat.extendScalars ρ).obj (ModuleCat.of B (EquationTerm B n q)) ≅
      ModuleCat.of S (EquationTerm S n q) := by
  letI := ρ.toAlgebra
  exact (equationTermBaseChange B S n q).toModuleIso

theorem equationTermExtendScalarsIso_d (ρ : B →+* S) {n : ℕ}
    (f : Fin n → B) (q : ℕ) :
    (ModuleCat.extendScalars ρ).map (ModuleCat.ofHom (equationDifferential f q)) ≫
        (equationTermExtendScalarsIso ρ n q).hom =
      (equationTermExtendScalarsIso ρ n (q + 1)).hom ≫
        ModuleCat.ofHom (equationDifferential (ρ ∘ f) q) := by
  letI := ρ.toAlgebra
  apply ModuleCat.hom_ext
  exact equationTermBaseChange_d B S f q

end ArithCoh.SerreLambda
