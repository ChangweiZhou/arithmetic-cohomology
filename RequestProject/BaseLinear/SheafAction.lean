module

public import RequestProject.SheafCohomology.SheafActionCohomologyCore
public import RequestProject.BaseLinear.CechLinearCore

public import RequestProject.BaseLinear.CechNaturality
public import RequestProject.SheafCohomology.CoeffLinear
public import RequestProject.Arith.TwoTermQuasiIso
public import RequestProject.BaseLinear.SectionModuleCore
public import FaltingsRRSectionRestrictionCompatibility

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

/-! ### Sheaf cohomology as an `R`-module -/

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]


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

end ArithCoh.SheafCoh
