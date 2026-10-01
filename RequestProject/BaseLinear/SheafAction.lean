module

public import RequestProject.BaseLinear.CechNaturality
public import RequestProject.SheafCohomology.CoeffLinear
public import RequestProject.Arith.TwoTermQuasiIso

/-!
# Round 4D (II–III): base-ring actions on sections, Čech cochains and sheaf cohomology

Let `F` be an abelian sheaf on a topological space with an action of a commutative ring `R` by
sheaf endomorphisms (`ρ : SheafRAction R F`, Round 4A).  For a scheme over `Spec R` this will be
multiplication by the image of `r` in the structure sheaf (`SchemeAction.lean`).

**Objects.**  The groups below are *type synonyms* of the Round-4C groups (so that no new Čech
theory is introduced), equipped with the `R`-module structure given by `ρ`:

* `RSec ρ W`: sections `F(W)`;  `rres ρ h : RSec ρ W →ₗ[R] RSec ρ W'` is restriction **(B1)**;
* `RC0 ρ W = ∏ᵢ RSec ρ (Wᵢ)`, `RC1`, `RC2`: Čech cochains, with the Round-4C differentials
  `cechD0R`, `cechD1R` (`R`-linear);  `RZ1 ρ W = ker cechD1R`;
* `cechD0ZR ρ W : RC0 ρ W →ₗ[R] RZ1 ρ W`: **the `R`-linear Čech complex (B5)**.  Its underlying
  `ℤ`-linear map *is* the Round-4C map: `cechD0ZR_restrictScalars` **(B6)** (`rfl`).
* `RH ρ q U = H^q(U, F)` (Mathlib's derived-functor cohomology), with the `R`-module structure
  `SheafRAction.h'Module` (`r` acts by `H'map (ρ.act r)`, functoriality of `Ext` in the sheaf).

**Linearity results.**
* `RH_restrict_smul`: restriction maps of sheaf cohomology are `R`-linear (B1 for `H^q`).
* `mayerVietoris_δ_smul`, `mayerVietoris_H0_linearEquiv`, `mayerVietoris_H1_linearEquiv`:
  the Mayer–Vietoris connecting map and the identifications `H⁰(U⊔V) ≃ ker`, `H¹(U⊔V) ≃ coker`
  are `R`-linear **(B2)**.
* `cechH0_linearEquiv`, `cechH1_linearEquiv`: the Round-4C Čech-to-sheaf equivalences in degrees
  `0` and `1` are `R`-linear **(B3)**; their underlying additive maps are the Round-4C ones
  (`cechH0_linearEquiv_apply`, `cechH1_linearEquiv_mk`).  The degree-one statement rests on the
  naturality theorem `cechH1_equiv_sheafH1_naturality` (hence on `extClass_naturality`).
-/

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

/-! ### Sheaf cohomology as an `R`-module -/

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- `H^q(U, F)` (Mathlib's derived-functor cohomology) with the `R`-module structure given by the
action of `ρ` by sheaf endomorphisms. -/
def RH (_ρ : SheafRAction R F) (q : ℕ) (U : Opens X) : Type u := F.H' q U

instance (q : ℕ) (U : Opens X) : AddCommGroup (RH ρ q U) :=
  inferInstanceAs (AddCommGroup (F.H' q U))

instance (q : ℕ) (U : Opens X) : Module R (RH ρ q U) := ρ.h'Module q U

lemma RH.smul_def {q : ℕ} {U : Opens X} (r : R) (x : RH ρ q U) :
    r • x = H'map (ρ.act r) q U x := rfl

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma H'map_eq_cohomologyPresheafFunctor
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ψ : F ⟶ G) (q : ℕ)
    (U : Opens X) (x : F.H' q U) :
    H'map ψ q U x = ((Sheaf.cohomologyPresheafFunctor _ q).map ψ).app (op U) x := rfl

/-- **(B1) for cohomology.** Restriction `H^q(U, F) → H^q(V, F)` of Mathlib's sheaf cohomology is
`R`-linear (naturality of the cohomology bifunctor in the sheaf). -/
def RH_restrict {q : ℕ} {U V : Opens X} (h : V ≤ U) : RH ρ q U →ₗ[R] RH ρ q V where
  toFun x := (F.cohomologyPresheaf q).map (homOfLE h).op x
  map_add' := map_add _
  map_smul' r x := by
    change _ = H'map (ρ.act r) q V _
    rw [H'map_eq_cohomologyPresheafFunctor]
    exact (ConcreteCategory.congr_hom
      (((Sheaf.cohomologyPresheafFunctor _ q).map (ρ.act r)).naturality (homOfLE h).op) x).symm

lemma RH_restrict_apply {q : ℕ} {U V : Opens X} (h : V ≤ U) (x : RH ρ q U) :
    RH_restrict ρ h x = (F.cohomologyPresheaf q).map (homOfLE h).op x := rfl

/-! ### (B2) Mayer–Vietoris -/

section MayerVietoris

variable (U V : Opens X)

/-- **(B2)** The Mayer–Vietoris connecting map `H⁰(U ⊓ V) → H¹(U ⊔ V)` is `R`-linear. -/
def mayerVietoris_δR : RH ρ 0 (U ⊓ V) →ₗ[R] RH ρ 1 (U ⊔ V) where
  toFun y := (Opens.mayerVietorisSquare U V).δ F 0 1 rfl y
  map_add' := map_add _
  map_smul' r y := (δ_naturality U V (ρ.act r) y).symm

lemma mayerVietoris_δR_apply (y : RH ρ 0 (U ⊓ V)) :
    mayerVietoris_δR ρ U V y = (Opens.mayerVietorisSquare U V).δ F 0 1 rfl y := rfl

/-- The two-open Čech differential `F(U) × F(V) → F(U ⊓ V)`, `R`-linearly. -/
def twoOpenDR : RSec ρ U × RSec ρ V →ₗ[R] RSec ρ (U ⊓ V) where
  toFun := twoOpenD F U V
  map_add' := map_add _
  map_smul' r p := (twoOpenD_naturality U V (ρ.act r) p).trans rfl

/-- **(B2), degree 0.** `H⁰(U ⊔ V, F) ≃ₗ[R] ker(F(U) × F(V) → F(U ⊓ V))`; the underlying additive
map is the Round-3B/4C `H0_union_equiv`. -/
def mayerVietoris_H0_linearEquiv : RH ρ 0 (U ⊔ V) ≃ₗ[R] LinearMap.ker (twoOpenDR ρ U V) where
  toFun x := ⟨(H0_union_equiv F U V x).1, (H0_union_equiv F U V x).2⟩
  invFun y := (H0_union_equiv F U V).symm ⟨y.1, y.2⟩
  left_inv x := by simp
  right_inv y := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_smul' r x := by
    apply Subtype.ext
    exact H0_union_equiv_naturality U V (ρ.act r) x

/-- **(B2), degree 1.** If `H¹(U, F) = H¹(V, F) = 0`, then
`H¹(U ⊔ V, F) ≃ₗ[R] coker(F(U) × F(V) → F(U ⊓ V))`; the underlying additive map is the
Round-3B/4C `H1_union_equiv`. -/
def mayerVietoris_H1_linearEquiv (hU : Subsingleton (F.H' 1 U)) (hV : Subsingleton (F.H' 1 V)) :
    RH ρ 1 (U ⊔ V) ≃ₗ[R] (RSec ρ (U ⊓ V) ⧸ LinearMap.range (twoOpenDR ρ U V)) :=
  { (H1_union_equiv F U V hU hV).trans (QuotientAddGroup.quotientAddEquivOfEq (by ext; rfl)) with
    map_smul' := fun r x => by
      obtain ⟨y, rfl⟩ := (H1_union_equiv F U V hU hV).symm.surjective x
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective y
      have h1 := H1_union_equiv_naturality U V (ρ.act r) hU hV hU hV
        ((H1_union_equiv F U V hU hV).symm (QuotientAddGroup.mk s))
      rw [AddEquiv.apply_symm_apply, cokerMap_mk] at h1
      simp only [AddEquiv.toFun_eq_coe, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
      exact (congrArg (QuotientAddGroup.quotientAddEquivOfEq _) h1).trans rfl }

end MayerVietoris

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
