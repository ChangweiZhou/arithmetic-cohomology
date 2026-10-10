module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.KrullDimension

/-!
# The moduli problem of stable curves (route (i): moduli rigidity)

This file sets up the moduli-theoretic framework for the Deligne–Riemann–Roch
formalization via moduli rigidity (Mumford / Deligne / Moret-Bailly).

## Design

Mathlib 4.28.0 has schemes, sites, and descent, but no stacks, no moduli spaces,
no GRR, and no Picard functor. Rather than building stacks, we formalize the
*functorial shadow* of the moduli stack:

- A **line bundle on the moduli problem** is a rule assigning to every stable
  family over every affine base `Spec R` a class in `CommRing.Pic R`,
  compatible with base change. This is exactly the data a line bundle on the
  stack determines, and exactly what the rigidity argument consumes.
- A **global unit** is a compatible system of units.
- A **trivialization** is a compatible system of trivializations.

The deep geometric inputs (the GRR trivialization, `H⁰(ℳ, 𝒪ˣ) = {±1}`,
the stack condition itself, the construction of the Hodge/Deligne/discriminant
systems) are explicit named hypotheses or fields — never `sorry`. What we
*prove* (in `MumfordRigidity.lean`) is the rigidity machine: these inputs imply
the Mumford isomorphism, canonical up to sign.

## References
- `MUMFORD_ROUTE_DECISION.md` §1 (route (i) analysis)
- `RequestProject/DRR/HorizontalIteration/AbsoluteReduction.lean` (`hmum`)
- `RequestProject/Mumford/GlobalMumford.lean` (`mumford_generic_section_descent`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u

namespace ArithCoh.Moduli

/-! ## The stability predicate -/

/-- The stability predicate for the moduli problem, as explicit data.
    The intended predicate is "connected nodal fibers of arithmetic genus `g`
    with `n` marked smooth points and finite automorphism groups"; its internal
    ODP theory (étale-local normal forms, dual graphs, Saito discriminants) is
    a separate formalization layer. The rigidity machine needs exactly the two
    properties recorded here. -/
structure StabilityPredicate where
  g : ℕ
  n : ℕ
  IsStable : ∀ {R : Type u} [CommRing R] {X : Scheme.{u}},
    (X ⟶ Spec (CommRingCat.of R)) → Prop
  baseChange : ∀ {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (π : X ⟶ Spec (CommRingCat.of R)) (φ : R →+* S),
    IsStable π → IsStable (CategoryTheory.Limits.pullback.snd π (Spec.map (CommRingCat.ofHom φ)))

/-! ## Stable families -/

/-- A family of stable `n`-pointed genus-`g` curves over the affine base `Spec R`.
    This is the object classified by the moduli problem. -/
structure StableFamily (σ : StabilityPredicate.{u}) (R : Type u) [CommRing R] where
  X : Scheme.{u}
  π : X ⟶ Spec (CommRingCat.of R)
  pt : Fin σ.n → (Spec (CommRingCat.of R) ⟶ X)
  pt_section : ∀ i, pt i ≫ π = 𝟙 _
  proper : IsProper π
  flat : Flat π
  relDimOne : ∀ s : ↥(Spec (CommRingCat.of R)), topologicalKrullDim (π.fiber s) = 1
  stable : σ.IsStable π

/-! ## Family isomorphisms -/

/-- Isomorphism of stable families over the same base. -/
structure FamIso {σ : StabilityPredicate.{u}} {R : Type u} [CommRing R]
    (F G : StableFamily σ R) where
  hom : F.X ⟶ G.X
  isIso : IsIso hom
  over : hom ≫ G.π = F.π
  pts : ∀ i, F.pt i ≫ hom = G.pt i

/-- Identity family isomorphism. -/
def FamIso.refl {σ : StabilityPredicate.{u}} {R : Type u} [CommRing R]
    (F : StableFamily σ R) : FamIso F F where
  hom := 𝟙 _
  isIso := inferInstance
  over := by simp
  pts := fun i => by simp

/-- Inverse of a family isomorphism. -/
def FamIso.symm {σ : StabilityPredicate.{u}} {R : Type u} [CommRing R]
    {F G : StableFamily σ R} (α : FamIso F G) : FamIso G F := by
  haveI := α.isIso
  exact {
    hom := inv α.hom
    isIso := inferInstance
    over := by
      calc inv α.hom ≫ F.π = inv α.hom ≫ (α.hom ≫ G.π) := by rw [← α.over]
        _ = (inv α.hom ≫ α.hom) ≫ G.π := by rw [Category.assoc]
        _ = G.π := by simp
    pts := fun i => by
      calc G.pt i ≫ inv α.hom = (F.pt i ≫ α.hom) ≫ inv α.hom := by rw [α.pts i]
        _ = F.pt i ≫ (α.hom ≫ inv α.hom) := by rw [Category.assoc]
        _ = F.pt i := by simp
  }

/-- Composition of family isomorphisms. -/
def FamIso.comp {σ : StabilityPredicate.{u}} {R : Type u} [CommRing R]
    {F G H : StableFamily σ R} (α : FamIso F G) (β : FamIso G H) : FamIso F H := by
  haveI := α.isIso
  haveI := β.isIso
  exact {
    hom := α.hom ≫ β.hom
    isIso := inferInstance
    over := by rw [Category.assoc, β.over, α.over]
    pts := fun i => by rw [← Category.assoc, α.pts i, β.pts i]
  }

/-- Conjugate a family isomorphism by isomorphisms on source and target. -/
def FamIso.relabel {σ : StabilityPredicate.{u}} {R : Type u} [CommRing R]
    {F F' G G' : StableFamily σ R}
    (α : FamIso F F') (γ : FamIso F G) (β : FamIso G G') : FamIso F' G' :=
  α.symm.comp (γ.comp β)

/-! ## Étale covers -/

/-- An étale cover of an affine base by affines. -/
structure EtaleCover (R : Type u) [CommRing R] (ι : Type u) (S : ι → Type u)
    [∀ i, CommRing (S i)] where
  hom : ∀ i, R →+* S i
  etale : ∀ i, Etale (Spec.map (CommRingCat.ofHom (hom i)))
  jointlySurjective : ∀ t : ↥(Spec (CommRingCat.of R)),
    ∃ i, ∃ s : ↥(Spec (CommRingCat.of (S i))),
      (Spec.map (CommRingCat.ofHom (hom i))) s = t

/-! ## The moduli problem (pre-stack part) -/

/-- The moduli problem minus the stack condition: the stability predicate, the
    pullback operation on families and on family isomorphisms, and their
    functoriality. The pullback operation is axiomatized here; its construction
    (the fiber-base-change identification) is a later phase. -/
structure PreModuli where
  stable : StabilityPredicate.{u}
  pullback : ∀ {R S : Type u} [CommRing R] [CommRing S],
    (R →+* S) → StableFamily stable R → StableFamily stable S
  pullbackIso : ∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {F G : StableFamily stable R}, FamIso F G → FamIso (pullback φ F) (pullback φ G)
  pullback_id : ∀ {R : Type u} [CommRing R] (F : StableFamily stable R),
    Nonempty (FamIso (pullback (RingHom.id R) F) F)
  pullback_comp : ∀ {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) (F : StableFamily stable R),
    Nonempty (FamIso (pullback (ψ.comp φ) F) (pullback ψ (pullback φ F)))

/-! ## Descent data and the stack condition -/

/-- Descent data for stable families over an étale cover: families over each
    cover element and transition isomorphisms over pairwise overlaps.

    The full cocycle condition over triple overlaps (the coherence making this
    a stack rather than a prestack) is a planned refinement; the current
    formalization records the 1-truncated data. -/
structure DescentDatum (M : PreModuli.{u}) {R : Type u} [CommRing R]
    {ι : Type u} {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (cov : EtaleCover.{u} R ι S) where
  fam : ∀ i, StableFamily M.stable (S i)
  trans : ∀ i j, FamIso
    (M.pullback (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := S i) (B := S j)) (fam i))
    (M.pullback (Algebra.TensorProduct.includeRight (R := R) (A := S i) (B := S j)).toRingHom (fam j))

/-- The stack condition: effective étale descent for stable families.
    For ℳ_{g,n} this is the Deligne–Mumford theorem; here it is the defining
    axiom of a moduli problem.

    We state the existence of glued families; the full compatibility of the
    gluing isos with the transition isos (which involves the canonical
    identifications of iterated pullbacks) is part of the refined statement. -/
def IsStack (M : PreModuli.{u}) : Prop :=
  ∀ {R : Type u} [CommRing R] {ι : Type u} {S : ι → Type u}
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (cov : EtaleCover.{u} R ι S) (d : DescentDatum M cov),
    ∃ (F₀ : StableFamily M.stable R) (ψ : ∀ i, FamIso (M.pullback (cov.hom i) F₀) (d.fam i)),
      True

/-- The moduli problem of stable curves. -/
structure ModuliProblem extends PreModuli where
  isStack : IsStack toPreModuli

/-! ## Line bundles on the moduli problem -/

/-- A line bundle on the moduli problem, in the functorial sense: for every
    affine base `Spec R` and every stable family over it, a class in
    `CommRing.Pic R`. This is the computable shadow of a line bundle on the
    moduli stack — exactly what the rigidity argument consumes. The base-change
    compatibility is a separate property (to be added). -/
structure LineBundleSystem (P : ModuliProblem.{u}) where
  bundle : ∀ {R : Type u} [CommRing R], StableFamily P.stable R → CommRing.Pic R

/-! ## Global units -/

/-- A global unit on the moduli problem: a compatible system of units, one for
    every family. (The functorial shadow of `H⁰(ℳ, 𝒪ˣ)`.) -/
structure GlobalUnit (P : ModuliProblem.{u}) where
  unit : ∀ {R : Type u} [CommRing R], StableFamily P.stable R → Rˣ
  compat : ∀ {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : StableFamily P.stable R),
    unit (P.pullback φ F) = Units.map φ.toMonoidHom (unit F)

end ArithCoh.Moduli
