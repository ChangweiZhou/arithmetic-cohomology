module

public import RequestProject.DRR.Steinitz
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.RingTheory.PicardGroup

/-!
# Picard invariance under changing the fraction-field ambient algebra

The Steinitz implementation models an invertible line as a unit of
`Submodule R K`, then sends that unit to `CommRing.Pic R`.
For any `R`-algebra equivalence `e : K ≃ₐ[R] K'`, we show that
mapping an invertible submodule along `e` preserves **its actual Picard
class**, without postulating a Picard-class equality.

Crucially, the mapped *submodule* is given by Mathlib's existing
multiplicative `Submodule.mapHom`. The proof of Picard invariance
uses the *concrete R-linear equivalence* on the corresponding subtype
modules and Mathlib's `CommRing.Pic.mk_eq_mk_iff`.

The final theorem also uses the existing Steinitz lemma
`unitsToPic_eq_of_eq_span_mul`: changing determinant bases introduces
one nonzero principal factor, which has trivial Picard class.

This module does NOT claim that the determinant ideals attached to two
independently chosen generic-fibre bases are already related by such a
factor. Producing that equality from the canonical tensor
semilinear equivalence remains a distinct, explicit linear-algebra
task. There are no global Mumford, GAGA or DRR hypotheses here.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR.FractionFieldPicard

variable {R K L : Type*} [CommRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra R L] [IsFractionRing R L]

/-- Transport a unit of the submodule semiring to an invertible
submodule of an R-algebra-isomorphic field. The map is genuinely
multiplicative; neither invertibility nor the target module is
manufactured by an axiom. -/
noncomputable def mapSubmoduleUnit
    (e : K ≃ₐ[R] L) (I : (Submodule R K)ˣ) :
    (Submodule R L)ˣ :=
  Units.map (Submodule.mapHom e.toAlgHom).toMonoidHom I

/-- The underlying submodule of the transported unit is the literal
image under the R-linear map associated with the field equivalence. -/
theorem mapSubmoduleUnit_val
    (e : K ≃ₐ[R] L) (I : (Submodule R K)ˣ) :
    ((mapSubmoduleUnit e I : (Submodule R L)ˣ) : Submodule R L) =
      Submodule.map e.toLinearMap (I : Submodule R K) := by
  simp [mapSubmoduleUnit, Submodule.mapHom_apply]

/-- **Unconditional Picard-class invariance for invertible submodules.**
This is an equality in the original Picard group of R, *not* a
comparison after extension of scalars or a chosen trivialization. -/
theorem unitsToPic_mapSubmoduleUnit
    (e : K ≃ₐ[R] L) (I : (Submodule R K)ˣ) :
    Submodule.unitsToPic R L (mapSubmoduleUnit e I) =
      Submodule.unitsToPic R K I := by
  have hmap :
      Submodule.map e.toLinearMap (I : Submodule R K) =
        ((mapSubmoduleUnit e I : (Submodule R L)ˣ) : Submodule R L) :=
    (mapSubmoduleUnit_val e I).symm
  let t : (I : Submodule R K) ≃ₗ[R]
      (mapSubmoduleUnit e I : Submodule R L) :=
    e.toLinearEquiv.ofSubmodules _ _ hmap
  rw [Submodule.unitsToPic_apply, Submodule.unitsToPic_apply]
  exact (CommRing.Pic.mk_eq_mk_iff).2 ⟨t.symm⟩

/-- The existing determinant-class construction is invariant under a
field equivalence if its determinant ideal is transported *exactly*.
This is a map-level hypothesis, not a Picard-class hypothesis. -/
theorem detClass_eq_of_detIdeal_map
    {V W : Type*}
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    [AddCommGroup W] [Module L W] [Module R W] [IsScalarTower R L W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (e : K ≃ₐ[R] L)
    (b : Module.Basis ι K V) (c : Module.Basis κ L W)
    (Λ : Submodule R V) (Γ : Submodule R W)
    (hΛ : IsUnit (detIdeal b Λ)) (hΓ : IsUnit (detIdeal c Γ))
    (hm : Submodule.map e.toLinearMap (detIdeal b Λ) = detIdeal c Γ) :
    detClass b Λ hΛ = detClass c Γ hΓ := by
  have hu : mapSubmoduleUnit e hΛ.unit = hΓ.unit := by
    apply Units.ext
    simpa only [mapSubmoduleUnit_val] using hm
  unfold detClass
  rw [← hu]
  exact (unitsToPic_mapSubmoduleUnit e hΛ.unit).symm

/-- Basis changes only add a nonzero principal ideal. The existing
Steinitz principal-factor theorem removes this factor, so it is
sufficient to construct the indicated ideal equality to transport
Steinitz classes across fraction-field models. -/
theorem detClass_eq_of_detIdeal_principal_map
    {V W : Type*}
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    [AddCommGroup W] [Module L W] [Module R W] [IsScalarTower R L W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (e : K ≃ₐ[R] L)
    (b : Module.Basis ι K V) (c : Module.Basis κ L W)
    (Λ : Submodule R V) (Γ : Submodule R W)
    (hΛ : IsUnit (detIdeal b Λ)) (hΓ : IsUnit (detIdeal c Γ))
    (x : L) (hx : x ≠ 0)
    (hm : detIdeal c Γ =
      Submodule.span R {x} *
        Submodule.map e.toLinearMap (detIdeal b Λ)) :
    detClass b Λ hΛ = detClass c Γ hΓ := by
  have hmapUnit :
      IsUnit (Submodule.map e.toLinearMap (detIdeal b Λ)) := by
    rw [← hΛ.unit_spec]
    rw [← mapSubmoduleUnit_val e hΛ.unit]
    exact (mapSubmoduleUnit e hΛ.unit).isUnit
  have hval :
      hmapUnit.unit = mapSubmoduleUnit e hΛ.unit := by
    apply Units.ext
    change Submodule.map e.toLinearMap (detIdeal b Λ) =
      ((mapSubmoduleUnit e hΛ.unit : (Submodule R L)ˣ) : Submodule R L)
    exact (mapSubmoduleUnit_val e hΛ.unit).symm
  have hprincipal :=
    unitsToPic_eq_of_eq_span_mul hΓ hmapUnit x hx hm
  change Submodule.unitsToPic R K hΛ.unit =
    Submodule.unitsToPic R L hΓ.unit
  calc
    Submodule.unitsToPic R K hΛ.unit =
        Submodule.unitsToPic R L (mapSubmoduleUnit e hΛ.unit) :=
      (unitsToPic_mapSubmoduleUnit e hΛ.unit).symm
    _ = Submodule.unitsToPic R L hmapUnit.unit :=
      congrArg (Submodule.unitsToPic R L) hval.symm
    _ = Submodule.unitsToPic R L hΓ.unit :=
      hprincipal.symm

end ArithCoh.DRR.FractionFieldPicard
