module

/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in RequestProject/Reuse/Anthropic/LICENSE.
Authors: Christian Merten
Extracted from Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09 for the Lean 4.28 dependency boundary: retain only rank,
base-change, and isomorphism compatibility required by the divisor product.
-/
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Category.Ring.Constructions

@[expose] public section

noncomputable section
universe u
open CategoryTheory TensorProduct
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

section

/-- The rank of a ring homomorphism `f : R →+* S` at a prime `x` of `R` is the rank of
`S` as an `R`-module at the stalk of `x`. -/
noncomputable def RingHom.finrank {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : PrimeSpectrum R) : ℕ :=
  letI : Algebra R S := f.toAlgebra
  Module.rankAtStalk S x

@[simp]
lemma RingHom.finrank_algebraMap :
    (algebraMap R S).finrank = Module.rankAtStalk (R := R) S := by
  ext
  rw [RingHom.finrank, toAlgebra_algebraMap]

lemma Algebra.rankAtStalk_eq_of_isPushout (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (R' S' : Type*) [CommRing R'] [CommRing S'] [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R R' S'] [IsScalarTower R S S']
    [Algebra.IsPushout R S R' S'] [Module.Flat R S] [Module.Finite R S] (x : PrimeSpectrum R') :
    Module.rankAtStalk S' x = Module.rankAtStalk S (PrimeSpectrum.comap (algebraMap R R') x) := by
  have : IsPushout R R' S S' := Algebra.IsPushout.symm inferInstance
  have := Module.rankAtStalk_eq_of_equiv (Algebra.IsPushout.equiv R R' S S').symm.toLinearEquiv
  rw [Module.rankAtStalk_eq_of_equiv (Algebra.IsPushout.equiv R R' S S').symm.toLinearEquiv,
    Module.rankAtStalk_baseChange]

lemma RingHom.finrank_comp_left_of_bijective {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (hf : Function.Bijective g) (h1 : f.Finite) (h2 : f.Flat)
    (x : PrimeSpectrum R) : (g.comp f).finrank x = f.finrank x := by
  algebraize [f, g, (g.comp f)]
  let e : S ≃ₐ[R] T := AlgEquiv.ofBijective (IsScalarTower.toAlgHom R S T) hf
  exact congrFun (Module.rankAtStalk_eq_of_equiv e.toLinearEquiv).symm x

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma RingHom.finrank_comp_right_of_bijective {R S T : Type u} [CommRing R] [CommRing S]
    [CommRing T] (f : R →+* S) (g : S →+* T) (hg : Function.Bijective f) (h1 : g.Finite)
    (h2 : g.Flat) (y : PrimeSpectrum R) (x : PrimeSpectrum S)
    (hy : y = PrimeSpectrum.comap f x) :
    (g.comp f).finrank y = g.finrank x := by
  subst hy
  algebraize [f, g, (g.comp f)]
  have : Module.Finite R T := h1.comp <| .of_surjective _ hg.2
  have : Module.Flat R T := (RingHom.Flat.of_bijective hg).comp h2
  haveI : CategoryTheory.IsIso (CommRingCat.ofHom f) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hg
  have hp : CategoryTheory.IsPushout (CommRingCat.ofHom (g.comp f))
      (CommRingCat.ofHom f) (𝟙 (CommRingCat.of T)) (CommRingCat.ofHom g) :=
    CategoryTheory.IsPushout.of_vert_isIso ⟨by ext; rfl⟩
  have : Algebra.IsPushout R T S T := CommRingCat.isPushout_iff_isPushout.mp hp
  exact (Algebra.rankAtStalk_eq_of_isPushout _ _ _ _ _).symm

lemma CommRingCat.finrank_eq_of_isPushout {R S T P : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ T}
    {inl : S ⟶ P} {inr : T ⟶ P} (h : CategoryTheory.IsPushout f g inl inr) (hf : f.hom.Flat)
    (hfin : f.hom.Finite) (x : PrimeSpectrum T) :
    inr.hom.finrank x = f.hom.finrank (PrimeSpectrum.comap g.hom x) := by
  algebraize [f.hom, g.hom, inl.hom, inr.hom, inl.hom.comp f.hom]
  have : IsScalarTower R T P := .of_algebraMap_eq' <| congr($(h.1.1).hom)
  have : Algebra.IsPushout R S T P := CommRingCat.isPushout_iff_isPushout.mp h
  exact Algebra.rankAtStalk_eq_of_isPushout R S T P x

end

