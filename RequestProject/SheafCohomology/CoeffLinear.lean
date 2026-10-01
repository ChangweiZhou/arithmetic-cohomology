module

public import RequestProject.SheafCohomology.P1TwistCoeff

/-!
# Round 4B, part IX: `R`-linearity of the coefficient-sheaf comparison (N5)

Mathlib's `Sheaf.H'` is an `Ext` group and carries no `R`-module structure.  As in Round 3B for
`O(n)`, we construct one geometrically on the cohomology of every coefficient sheaf
`Hom_R(N, A)`:

* `coeffAct ρ N r : Hom_R(N, A) ⟶ Hom_R(N, A)`, `φ ↦ φ ∘ (r • ·)` (`= r · φ`), an actual sheaf
  endomorphism; these form a `SheafRAction` (`coeffAction`).
* `SheafRAction.h'Module`: any `SheafRAction` makes every `H^q(W, A)` an `R`-module through
  functoriality of `Ext` in the sheaf.
* The key identity `coeffAct r ≫ ev_ν = ev_ν ≫ (r · -)` (`coeffAct_comp_evalHom`).

On `ℙ¹_R` this gives an `R`-module structure on `H^j(ℙ¹_R, O(n) ⊗ M)` (`twistCoeffH'Module`), and
**(N5)** `P1TwistCoeff_sheafH_linearEquiv : H^j(ℙ¹_R, O(n) ⊗ M) ≃ₗ[R] H^j(ℙ¹_R, O(n)) ⊗_R M` for
every `j` and every finite projective `M`, upgrading the additive Round-4A comparison (C2): its
underlying additive map *is* `P1TwistCoeff_sheafH_equiv`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Opposite TopologicalSpace TensorProduct

namespace ArithCoh.SheafCoh

variable {X : TopCat.{u}}
variable {R : Type v} [CommRing R] {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A) (N : Type u) [AddCommGroup N] [Module R N]

/-- On sections of `Hom_R(N, A)`: `φ ↦ φ ∘ (r • ·)`. -/
def coeffActSec (r : R) (W : Opens X) : coeffSub ρ N W →+ coeffSub ρ N W where
  toFun φ := ⟨φ.1.comp (DistribSMul.toAddMonoidHom N r), fun s ν => by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply,
      DistribSMul.toAddMonoidHom_apply]
    rw [smul_comm, coeffSub_smul]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma coeffActSec_apply (r : R) (W : Opens X) (φ : coeffSub ρ N W) (ν : N) :
    (coeffActSec ρ N r W φ).1 ν = φ.1 (r • ν) := rfl

/-- **The `R`-action on the coefficient sheaf** `Hom_R(N, A)`: the sheaf endomorphism
`φ ↦ φ ∘ (r • ·)`. -/
def coeffAct (r : R) : coeffSheaf ρ N ⟶ coeffSheaf ρ N :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom (coeffActSec ρ N r W.unop)
     naturality := fun _ _ _ => by ext φ; rfl }⟩

@[simp] lemma coeffAct_app (r : R) (W : Opens X) (φ : coeffSub ρ N W) :
    (((coeffAct ρ N r).val.app (op W) φ : coeffSub ρ N W)).1 =
      φ.1.comp (DistribSMul.toAddMonoidHom N r) := rfl

/-- `coeffAct r ≫ ev_ν = ev_{r ν}`. -/
lemma coeffAct_comp_evalHom' (r : R) (ν : N) :
    coeffAct ρ N r ≫ evalHom ρ N ν = evalHom ρ N (r • ν) := by
  apply Sheaf.hom_ext
  ext W φ
  rfl

/-- **Key identity**: `coeffAct r ≫ ev_ν = ev_ν ≫ (r · -)`. -/
lemma coeffAct_comp_evalHom (r : R) (ν : N) :
    coeffAct ρ N r ≫ evalHom ρ N ν = evalHom ρ N ν ≫ ρ.act r := by
  rw [coeffAct_comp_evalHom', evalHom_comp_act]

/-- The coefficient sheaf `Hom_R(N, A)` carries an `R`-action by sheaf endomorphisms. -/
def coeffAction : SheafRAction R (coeffSheaf ρ N) where
  act := coeffAct ρ N
  act_one := by
    apply Sheaf.hom_ext
    ext W φ
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ν
    change φ.1 ((1 : R) • ν) = φ.1 ν
    rw [one_smul]
  act_mul r s := by
    apply Sheaf.hom_ext
    ext W φ
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ν
    change φ.1 ((r * s) • ν) = φ.1 (s • r • ν)
    rw [smul_smul, mul_comm]
  act_add r s := by
    apply Sheaf.hom_ext
    ext W φ
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro ν
    change φ.1 ((r + s) • ν) = φ.1 (r • ν) + φ.1 (s • ν)
    rw [add_smul, map_add]

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

variable {ρ} in
/-- **`R`-module structure on `H^q(W, A)` from a `SheafRAction`**: `r` acts through
`H'map (ρ.act r)`. -/
def SheafRAction.h'Module (ρ : SheafRAction R A) (q : ℕ) (W : Opens X) :
    Module R (A.H' q W : AddCommGrpCat.{u}) where
  smul r x := H'map (ρ.act r) q W x
  one_smul x := by
    change H'map (ρ.act 1) q W x = x
    rw [ρ.act_one]
    exact H'map_id _ _ _ x
  mul_smul r s x := by
    change H'map (ρ.act (r * s)) q W x = H'map (ρ.act r) q W (H'map (ρ.act s) q W x)
    rw [ρ.act_mul]
    exact H'map_comp _ _ _ _ _
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul r s x := by
    change H'map (ρ.act (r + s)) q W x = H'map (ρ.act r) q W x + H'map (ρ.act s) q W x
    rw [ρ.act_add]
    exact H'map_add _ _ _ _ _
  zero_smul x := by
    change H'map (ρ.act 0) q W x = 0
    rw [ρ.act_zero]
    exact H'map_zero _ _ _ _ _

end ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

open AlgebraicGeometry ArithCoh.Geom ArithCoh.SheafCoh

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- **`R`-module structure on `H^j(W, O(n) ⊗ M)`**: `r` acts through the geometric sheaf
endomorphism `coeffAct r` of the coefficient sheaf (multiplication by the constant `r`). -/
instance twistCoeffH'Module (n : ℤ) (q : ℕ) (W : (P1Proj R).Opens) :
    Module R ((twistCoeffAb R M n).H' q W : AddCommGrpCat.{u}) :=
  (coeffAction (p1TwistAction R n).toAb (Module.Dual R M)).h'Module q W

lemma twistCoeff_smul_def (n : ℤ) (q : ℕ) (W : (P1Proj R).Opens) (r : R)
    (x : ((twistCoeffAb R M n).H' q W : AddCommGrpCat.{u})) :
    r • x = H'map (coeffAct (p1TwistAction R n).toAb (Module.Dual R M) r) q W x := rfl

variable [Module.Finite R M] [Module.Projective R M]

/-- The Round-4A comparison (C2) commutes with the `R`-actions. -/
theorem P1TwistCoeff_sheafH_equiv_smul (n : ℤ) (j : ℕ) (r : R)
    (x : (twistCoeffAb R M n).H' j ⊤) :
    P1TwistCoeff_sheafH_equiv R M n j (r • x) = r • P1TwistCoeff_sheafH_equiv R M n j x := by
  apply (homDualTensorEquiv R M ((twistAb R n).H' j ⊤)).injective
  rw [LinearEquiv.map_smul]
  ext ψ
  change tensorToHomDual R M _ _ ψ = (r • tensorToHomDual R M _ _) ψ
  rw [LinearMap.smul_apply, P1TwistCoeff_sheafH_equiv_spec, P1TwistCoeff_sheafH_equiv_spec,
    twistCoeff_smul_def, twist_smul_def, ← H'map_comp, ← H'map_comp, coeffAct_comp_evalHom]
  rfl

/-- **(N5) `R`-linear coefficient comparison.**  For a finite projective `R`-module `M` and every
degree `j`,

  `H^j(ℙ¹_R, O(n) ⊗ M) ≃ₗ[R] H^j(ℙ¹_R, O(n)) ⊗_R M`,

where both sides carry their geometric `R`-module structures (multiplication by constants on the
sheaves).  The underlying additive map is the Round-4A comparison `P1TwistCoeff_sheafH_equiv`. -/
def P1TwistCoeff_sheafH_linearEquiv (n : ℤ) (j : ℕ) :
    (twistCoeffAb R M n).H' j ⊤ ≃ₗ[R] (twistAb R n).H' j ⊤ ⊗[R] M :=
  { P1TwistCoeff_sheafH_equiv R M n j with
    map_smul' := P1TwistCoeff_sheafH_equiv_smul R M n j }

@[simp] lemma P1TwistCoeff_sheafH_linearEquiv_toAddEquiv (n : ℤ) (j : ℕ) :
    (P1TwistCoeff_sheafH_linearEquiv R M n j).toAddEquiv = P1TwistCoeff_sheafH_equiv R M n j :=
  rfl

lemma P1TwistCoeff_sheafH_linearEquiv_apply (n : ℤ) (j : ℕ) (x : (twistCoeffAb R M n).H' j ⊤) :
    P1TwistCoeff_sheafH_linearEquiv R M n j x = P1TwistCoeff_sheafH_equiv R M n j x := rfl

end ArithCoh.P1Geom
