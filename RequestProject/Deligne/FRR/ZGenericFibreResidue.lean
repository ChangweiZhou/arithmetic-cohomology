import RequestProject.Deligne.FRR.ZGenericFibre
import RequestProject.Deligne.FRR.ZPreimmersionStalk
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ResidueField

/-! # Constants and residue fields along the generic fibre (worker wF1, row Z15 (a))

`R` a domain, `K = Frac R`, `f : X ⟶ Spec R`, `ι : X_K → X` (`ZGenericFibre`).
* `frrZBaseGerm f y : R → O_{X,y}` (`r ↦ germ_y(f^♯ r)`; FRR's `germ ⊤ y (actualRRBaseConst C r)`),
  `frrZBaseGerm_isUnit_iff` (unit iff `r ∉ 𝔭_{f y}`), `frrZ_fromSpecStalk_comp` (`Spec O_{X,y} → X → Spec R`
  is `Spec` of the constants).
* `frrZStalkK f K y hy : K → O_{X,y}` for `y` over `⊥`; **`frrZStalkK_isScalarTower`**: compatible with
  `K = Frac R → F` for any field `F ⊇ O_{X,y}` whose constants factor through `O_{X,y}`.
* **`frrZ_residue_compat`**, **`frrZ_residueFieldMap_stalkK`**: for `φ : K → κ(x)` with
  `Spec φ = (Spec κ(x) → X_K → Spec K)`, the residue-field iso `κ(ι x) ≅ κ(x)` is `K`-linear;
  `frrZResidueAlgEquiv : κ(ι x) ≃ₐ[K] κ(x)`, `frrZ_residue_finite` (`κ(ι x)` finite over `K` if `φ` is finite).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Deligne.FRR
universe u
variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The constants `R → O_{X,y}`: `r ↦ germ_y (f^♯ r)`. -/
def frrZBaseGerm (y : X) : R →+* X.presheaf.stalk y :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ y trivial).hom

theorem frrZBaseGerm_apply (y : X) (r : R) : frrZBaseGerm f y r =
    X.presheaf.germ ⊤ y trivial (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)) := rfl

/-- A constant is a unit at `y` iff it is not in the prime below `y`. -/
theorem frrZBaseGerm_isUnit_iff (y : X) (r : R) :
    IsUnit (frrZBaseGerm f y r) ↔ r ∉ (f y).asIdeal := by
  rw [frrZBaseGerm_apply, ← Scheme.mem_basicOpen_top, ← Scheme.preimage_basicOpen_top]
  change f y ∈ (Spec _).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) ↔ _
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- `Spec O_{X,y} → X → Spec R` is `Spec` of the constants. -/
theorem frrZ_fromSpecStalk_comp (y : X) : X.fromSpecStalk y ≫ f =
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ y trivial) := by
  calc X.fromSpecStalk y ≫ f = X.fromSpecStalk y ≫ f ≫ (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by simp
    _ = X.fromSpecStalk y ≫ X.toSpecΓ ≫ Spec.map f.appTop ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
          rw [Scheme.toSpecΓ_naturality_assoc]
    _ = _ := by
          rw [Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp, ← Spec.map_comp, Category.assoc]

variable [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **`K → O_{X,y}`** at a point `y` over `⊥` (nonzero constants are units there). -/
def frrZStalkK (y : X) (hy : (f y).asIdeal = ⊥) : K →+* X.presheaf.stalk y :=
  IsLocalization.lift (M := nonZeroDivisors R) (g := frrZBaseGerm f y) fun r =>
    (frrZBaseGerm_isUnit_iff f y r).mpr (by rw [hy, Ideal.mem_bot]; exact nonZeroDivisors.ne_zero r.2)

theorem frrZStalkK_algebraMap (y : X) (hy : (f y).asIdeal = ⊥) (r : R) :
    frrZStalkK f K y hy (algebraMap R K r) = frrZBaseGerm f y r :=
  IsLocalization.lift_eq _ _

/-- **Compatibility with the constants of a field `F ⊇ O_{X,y}`**: if `c : R → F` is the constants
through `O_{X,y}`, then `K → O_{X,y} → F` is `K = Frac R → F` (`IsFractionRing.lift`). -/
theorem frrZStalkK_isScalarTower (y : X) (hy : (f y).asIdeal = ⊥) {F : Type u} [Field F]
    [Algebra (X.presheaf.stalk y) F] (c : R →+* F) (hc : Function.Injective c)
    (hcb : ∀ r, c r = algebraMap (X.presheaf.stalk y) F (frrZBaseGerm f y r)) :
    letI := (frrZStalkK f K y hy).toAlgebra
    letI : Algebra K F := (IsFractionRing.lift hc : K →+* F).toAlgebra
    IsScalarTower K (X.presheaf.stalk y) F := by
  letI := (frrZStalkK f K y hy).toAlgebra
  letI : Algebra K F := (IsFractionRing.lift hc : K →+* F).toAlgebra
  refine IsScalarTower.of_algebraMap_eq' ?_
  refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r => ?_)
  change IsFractionRing.lift hc (algebraMap R K r) =
    algebraMap (X.presheaf.stalk y) F (frrZStalkK f K y hy (algebraMap R K r))
  rw [IsFractionRing.lift_algebraMap, frrZStalkK_algebraMap, hcb]

omit [IsDomain R] [IsFractionRing R K] in
/-- **Compatibility of residue fields over `K`**: if `φ : K → κ(x)` gives `Spec κ(x) → X_K → Spec K`,
then `φ` restricted to `R` is `R → O_{X,ι x} → κ(ι x) ≅ κ(x)`. -/
theorem frrZ_residue_compat (x : frrZGenFib K f)
    (φ : CommRingCat.of K ⟶ (frrZGenFib K f).residueField x)
    (hφ : Spec.map φ = (frrZGenFib K f).fromSpecResidueField x ≫ pullback.snd f (frrZGenBase K)) :
    CommRingCat.ofHom (algebraMap R K) ≫ φ =
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ (frrZGenFibι K f x) trivial) ≫ X.residue (frrZGenFibι K f x) ≫
        (frrZGenFibι K f).residueFieldMap x := by
  apply Spec.map_injective
  rw [Spec.map_comp, hφ, Category.assoc, ← pullback.condition, Spec.map_comp, Spec.map_comp,
    Category.assoc, ← frrZ_fromSpecStalk_comp, ← Category.assoc (Spec.map (X.residue _)),
    ← Scheme.fromSpecResidueField, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]

theorem frrZ_genericFibre_over_bot (x : frrZGenFib K f) : (f (frrZGenFibι K f x)).asIdeal = ⊥ := by
  rw [frrZ_genericFibre_over]

/-- **The residue-field isomorphism `κ(ι x) ≅ κ(x)` is `K`-linear** (`K` acting on `κ(ι x)` through
`frrZStalkK`, on `κ(x)` through `φ`). -/
theorem frrZ_residueFieldMap_stalkK (x : frrZGenFib K f)
    (φ : CommRingCat.of K ⟶ (frrZGenFib K f).residueField x)
    (hφ : Spec.map φ = (frrZGenFib K f).fromSpecResidueField x ≫ pullback.snd f (frrZGenBase K))
    (a : K) : (frrZGenFibι K f).residueFieldMap x (IsLocalRing.residue _
      (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x) a)) = φ a := by
  have h : ((frrZGenFibι K f).residueFieldMap x).hom.comp ((IsLocalRing.residue _).comp
      (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x))) = φ.hom := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors R) (RingHom.ext fun r => ?_)
    have := congrArg (fun ψ => ψ.hom r) (frrZ_residue_compat f K x φ hφ)
    change (frrZGenFibι K f).residueFieldMap x (IsLocalRing.residue _
      (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x) (algebraMap R K r))) = φ (algebraMap R K r)
    rw [frrZStalkK_algebraMap]
    exact this.symm
  exact congrArg (fun ψ : K →+* _ => ψ a) h

/-- The residue-field isomorphism as a ring isomorphism `κ(ι x) ≃+* κ(x)`. -/
def frrZResidueEquiv (x : frrZGenFib K f) :
    IsLocalRing.ResidueField (X.presheaf.stalk (frrZGenFibι K f x)) ≃+*
      (frrZGenFib K f).residueField x :=
  (asIso ((frrZGenFibι K f).residueFieldMap x)).commRingCatIsoToRingEquiv

/-- **`κ(ι x) ≃ₐ[K] κ(x)`**. -/
def frrZResidueAlgEquiv (x : frrZGenFib K f)
    (φ : CommRingCat.of K ⟶ (frrZGenFib K f).residueField x)
    (hφ : Spec.map φ = (frrZGenFib K f).fromSpecResidueField x ≫ pullback.snd f (frrZGenBase K)) :
    letI := (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x)).toAlgebra
    letI := φ.hom.toAlgebra
    IsLocalRing.ResidueField (X.presheaf.stalk (frrZGenFibι K f x)) ≃ₐ[K]
      (frrZGenFib K f).residueField x :=
  letI := (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x)).toAlgebra
  letI := φ.hom.toAlgebra
  AlgEquiv.ofRingEquiv (f := frrZResidueEquiv f K x) fun a =>
    frrZ_residueFieldMap_stalkK f K x φ hφ a

/-- **`κ(ι x)` is finite over `K`** when `φ` is finite. -/
theorem frrZ_residue_finite (x : frrZGenFib K f)
    (φ : CommRingCat.of K ⟶ (frrZGenFib K f).residueField x)
    (hφ : Spec.map φ = (frrZGenFib K f).fromSpecResidueField x ≫ pullback.snd f (frrZGenBase K))
    (hfin : φ.hom.Finite) :
    letI := (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x)).toAlgebra
    Module.Finite K (IsLocalRing.ResidueField (X.presheaf.stalk (frrZGenFibι K f x))) := by
  letI := (frrZStalkK f K _ (frrZ_genericFibre_over_bot f K x)).toAlgebra
  letI := φ.hom.toAlgebra
  haveI : Module.Finite K ((frrZGenFib K f).residueField x) := hfin
  exact Module.Finite.equiv (frrZResidueAlgEquiv f K x φ hφ).symm.toLinearEquiv

end ArithCoh.Deligne.FRR
