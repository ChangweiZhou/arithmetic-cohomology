module

public import RequestProject.BaseLinear.CechNaturalityCore
public import RequestProject.SheafCohomology.SheafActionSectionsCore
public import RequestProject.Arith.TwoTermQuasiIsoCore

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Opposite TopologicalSpace Limits

namespace ArithCoh.SheafCoh

variable {X : TopCat.{u}} {R : Type v} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : SheafRAction R F)

/-! ### Sections -/

/-- Sections `F(W)`, as an `R`-module through `ρ`. -/
def RSec (_ρ : SheafRAction R F) (W : Opens X) : Type u := F.val.obj (op W)

instance (W : Opens X) : AddCommGroup (RSec ρ W) :=
  inferInstanceAs (AddCommGroup (F.val.obj (op W)))

instance (W : Opens X) : Module R (RSec ρ W) where
  smul r x := ρ.smul W r x
  one_smul x := ρ.smul_one W x
  mul_smul r s x := ρ.smul_mul W r s x
  smul_zero r := map_zero (ρ.smul W r)
  smul_add r x y := map_add (ρ.smul W r) x y
  add_smul r s x := ρ.smul_add W r s x
  zero_smul x := ρ.smul_zero' W x

lemma RSec.smul_def {W : Opens X} (r : R) (x : RSec ρ W) :
    r • x = (ρ.act r).val.app (op W) x := rfl

/-- **(B1)** Restriction of sections is `R`-linear. -/
def rres {W W' : Opens X} (h : W' ≤ W) : RSec ρ W →ₗ[R] RSec ρ W' where
  toFun := sres F h
  map_add' := map_add _
  map_smul' r x := (ρ.smul_naturality h r x).symm

@[simp] lemma rres_apply {W W' : Opens X} (h : W' ≤ W) (x : RSec ρ W) :
    rres ρ h x = sres F h x := rfl

/-! ### The `R`-linear Čech complex -/

variable {κ : Type u} (W : κ → Opens X)

/-- Čech `0`-cochains with their `R`-module structure. -/
abbrev RC0 : Type u := ∀ i, RSec ρ (W i)
/-- Čech `1`-cochains with their `R`-module structure. -/
abbrev RC1 : Type u := ∀ i j, RSec ρ (W i ⊓ W j)
/-- Čech `2`-cochains with their `R`-module structure. -/
abbrev RC2 : Type u := ∀ i j k, RSec ρ (W i ⊓ W j ⊓ W k)

/-- The Round-4C differential `δ⁰`, as an `R`-linear map. -/
def cechD0R : RC0 ρ W →ₗ[R] RC1 ρ W where
  toFun := cechD0 F W
  map_add' := map_add _
  map_smul' r b := by
    ext i j
    change sres F _ ((ρ.act r).val.app _ (b j)) - sres F _ ((ρ.act r).val.app _ (b i)) =
      (ρ.act r).val.app _ (sres F _ (b j) - sres F _ (b i))
    rw [map_sub, ← sres_naturality, ← sres_naturality]

/-- The Round-4C differential `δ¹`, as an `R`-linear map. -/
def cechD1R : RC1 ρ W →ₗ[R] RC2 ρ W where
  toFun := cechD1 F W
  map_add' := map_add _
  map_smul' r c := by
    ext i j k
    change sres F _ ((ρ.act r).val.app _ (c i j)) + sres F _ ((ρ.act r).val.app _ (c j k)) -
        sres F _ ((ρ.act r).val.app _ (c i k)) =
      (ρ.act r).val.app _ (sres F _ (c i j) + sres F _ (c j k) - sres F _ (c i k))
    rw [map_sub, map_add, ← sres_naturality, ← sres_naturality, ← sres_naturality]

/-- Čech `1`-cocycles, an `R`-submodule. -/
abbrev RZ1 : Submodule R (RC1 ρ W) := LinearMap.ker (cechD1R ρ W)

/-- **(B5) The `R`-linear Čech complex** `C⁰ →ₗ[R] Ž¹`. -/
def cechD0ZR : RC0 ρ W →ₗ[R] RZ1 ρ W :=
  (cechD0R ρ W).codRestrict _ (fun b => cechD1_cechD0 (F := F) (W := W) b)

@[simp] lemma cechD0ZR_coe (b : RC0 ρ W) :
    ((cechD0ZR ρ W b : RZ1 ρ W) : RC1 ρ W) = cechD0 F W b := rfl

/-- **(B6)** The underlying `ℤ`-linear map of the `R`-linear Čech complex is the Round-4C
`ℤ`-linear Čech complex `(cechD0Z F W).toIntLinearMap` (definitionally). -/
theorem cechD0ZR_restrictScalars :
    (cechD0ZR ρ W).restrictScalars ℤ = (cechD0Z F W).toIntLinearMap := rfl

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-! ### (B3) The Čech-to-sheaf equivalences are `R`-linear -/

section Cech

variable {W} {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W)

/-- **(B3), degree 0.** `H⁰` of the `R`-linear Čech complex is `R`-linearly the sheaf `H⁰(U, F)`.
The underlying additive map is the Round-4C `cechH0_equiv_sheafH0` (inverted). -/
def cechH0_linearEquiv : TwoTermH0 (cechD0ZR ρ W) ≃ₗ[R] RH ρ 0 U where
  toFun b := (cechH0_equiv_sheafH0 (F := F) hWU hcov).symm ⟨b.1, b.2⟩
  invFun x := ⟨(cechH0_equiv_sheafH0 (F := F) hWU hcov x).1,
    (cechH0_equiv_sheafH0 (F := F) hWU hcov x).2⟩
  left_inv b := by simp
  right_inv x := by simp
  map_add' x y := map_add (cechH0_equiv_sheafH0 (F := F) hWU hcov).symm
    (⟨x.1, x.2⟩ : CechH0 F W) ⟨y.1, y.2⟩
  map_smul' r b := by
    apply (cechH0_equiv_sheafH0 (F := F) hWU hcov).injective
    change _ = cechH0_equiv_sheafH0 (F := F) hWU hcov (H'map (ρ.act r) 0 U _)
    rw [cechH0_equiv_sheafH0_naturality (ρ.act r) hWU hcov, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]
    rfl

lemma cechH0_linearEquiv_symm_apply (x : RH ρ 0 U) :
    ((cechH0_linearEquiv ρ hWU hcov).symm x : RC0 ρ W) =
      (cechH0_equiv_sheafH0 (F := F) hWU hcov x : CechC0 F W) := rfl

/-- `TwoTermH1` of the `R`-linear Čech complex is additively the Round-4C Čech `Ȟ¹`. -/
def cechH1RAddEquiv : TwoTermH1 (cechD0ZR ρ W) ≃+ CechH1 F W :=
  QuotientAddGroup.quotientAddEquivOfEq (by ext; rfl)

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma cechH1RAddEquiv_mk (z : RZ1 ρ W) :
    cechH1RAddEquiv ρ (Submodule.Quotient.mk z) = QuotientAddGroup.mk (s := (cechD0Z F W).range)
      ⟨z.1, z.2⟩ := rfl

variable [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] [Finite κ]

/-- **(B3), degree 1.** If `H¹(Wᵢ, F) = 0` for all `i`, then `H¹` of the `R`-linear Čech complex is
`R`-linearly the sheaf cohomology `H¹(U, F)`.  The underlying additive map is the Round-4C
`cechH1_equiv_sheafH1`. -/
def cechH1_linearEquiv (hW1 : ∀ i, Subsingleton (F.H' 1 (W i))) :
    TwoTermH1 (cechD0ZR ρ W) ≃ₗ[R] RH ρ 1 U :=
  { (cechH1RAddEquiv ρ).trans (cechH1_equiv_sheafH1 (F := F) hWU hcov hW1) with
    map_smul' := fun r x => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change cechH1_equiv_sheafH1 (F := F) hWU hcov hW1 (cechH1RAddEquiv ρ
          (Submodule.Quotient.mk (r • z))) =
        H'map (ρ.act r) 1 U (cechH1_equiv_sheafH1 (F := F) hWU hcov hW1
          (cechH1RAddEquiv ρ (Submodule.Quotient.mk z)))
      rw [← cechH1_equiv_sheafH1_naturality (ρ.act r) hWU hcov hW1 hW1]
      rfl }

lemma cechH1_linearEquiv_mk (hW1 : ∀ i, Subsingleton (F.H' 1 (W i))) (z : RZ1 ρ W) :
    cechH1_linearEquiv ρ hWU hcov hW1 (Submodule.Quotient.mk z) =
      cechH1_equiv_sheafH1 (F := F) hWU hcov hW1 (QuotientAddGroup.mk ⟨z.1, z.2⟩) := rfl

end Cech

end ArithCoh.SheafCoh
