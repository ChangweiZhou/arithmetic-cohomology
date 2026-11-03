import RequestProject.Deligne.Lemma48

/-!
# Determinant functors (Deligne 4.3), abstractly

`FPModN R n` bundles a finite projective `R`-module of constant rank `n`. These modules, their
isomorphisms and short exact sequences form the constant-rank part of
`Vect(Spec R)`, graded by one natural number. Over a disconnected ring this
excludes projectives with unequal ranks on different components. A geometric
consumer must supply its actual constant-rank identification; the construction
does not assert a locally-constant-rank extension.

A **determinant functor** `DetData P` into a braided monoidal category `P` is Deligne's
system 4.3:
* (functor) `obj`, `map`, `map_refl`, `map_trans`;
* (a) `sig`, natural in isomorphisms of exact sequences (`sig_natural`);
* (b)/(c) `zero : obj 0 ≅ 𝟙`, with `sig_right` and `sig_left`;
* (d) `sig_assoc`;
* (4.3.1) `sig_comm`.

`detData : DetData (GrLine R)` is `det` (`DetFunctor.lean`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct Module

universe u v w

namespace ArithCoh.Deligne

variable (R : Type u) [CommRing R]

/-- A finite projective `R`-module of constant rank `n`. -/
structure FPModN (n : ℕ) where
  M : ModuleCat.{u} R
  [fin : Module.Finite R M]
  [proj : Module.Projective R M]
  hr : HasRank (R := R) M n

attribute [instance] FPModN.fin FPModN.proj

variable [Nontrivial R]

instance : Module.Projective R PUnit.{u + 1} :=
  Module.Projective.of_free

/-- The zero module, of rank `0`. -/
def zeroMod : FPModN R 0 := ⟨ModuleCat.of R PUnit.{u + 1}, hasRank_punit⟩

variable {R}

/-- The product, of rank `a + c`. -/
def prodMod {a c : ℕ} (A : FPModN R a) (C : FPModN R c) : FPModN R (a + c) :=
  ⟨ModuleCat.of R (A.M × C.M), fun p => by rw [rankAtStalk_prod, Pi.add_apply, A.hr p, C.hr p]⟩

variable (R) in
/-- **Deligne's determinant functors** `(Vect, is) → P` (4.3(a)–(d) and (4.3.1)). -/
structure DetData (P : Type v) [Category.{w} P] [MonoidalCategory P] [BraidedCategory P] where
  obj : ∀ {n : ℕ}, FPModN R n → P
  map : ∀ {n : ℕ} {A A' : FPModN R n}, (A.M ≃ₗ[R] A'.M) → (obj A ≅ obj A')
  map_refl : ∀ {n : ℕ} (A : FPModN R n), map (LinearEquiv.refl R A.M) = Iso.refl _
  map_trans : ∀ {n : ℕ} {A A' A'' : FPModN R n} (e : A.M ≃ₗ[R] A'.M) (e' : A'.M ≃ₗ[R] A''.M),
    map (e.trans e') = map e ≪≫ map e'
  sig : ∀ {a b c : ℕ} {A : FPModN R a} {B : FPModN R b} {C : FPModN R c}
    {i : A.M →ₗ[R] B.M} {π : B.M →ₗ[R] C.M}, ShortExact i π → (obj B ≅ obj A ⊗ obj C)
  sig_natural : ∀ {a b c : ℕ} {A A' : FPModN R a} {B B' : FPModN R b} {C C' : FPModN R c}
    {i : A.M →ₗ[R] B.M} {π : B.M →ₗ[R] C.M} {i' : A'.M →ₗ[R] B'.M} {π' : B'.M →ₗ[R] C'.M}
    (h : ShortExact i π) (h' : ShortExact i' π')
    (eA : A.M ≃ₗ[R] A'.M) (eB : B.M ≃ₗ[R] B'.M) (eC : C.M ≃ₗ[R] C'.M),
    eB.toLinearMap ∘ₗ i = i' ∘ₗ eA.toLinearMap → π' ∘ₗ eB.toLinearMap = eC.toLinearMap ∘ₗ π →
    (map eB).hom ≫ (sig h').hom = (sig h).hom ≫ ((map eA).hom ⊗ₘ (map eC).hom)
  zero : obj (zeroMod R) ≅ 𝟙_ P
  sig_right : ∀ {a : ℕ} {A B : FPModN R a} (φ : A.M ≃ₗ[R] B.M),
    (sig (B := B) (C := zeroMod R) (shortExact_right φ)).hom ≫ (𝟙 _ ⊗ₘ zero.hom) ≫ (ρ_ _).hom =
      (map φ.symm).hom
  sig_left : ∀ {a : ℕ} {A B : FPModN R a} (φ : A.M ≃ₗ[R] B.M),
    (sig (A := zeroMod R) (B := A) (shortExact_left φ)).hom ≫ (zero.hom ⊗ₘ 𝟙 _) ≫ (λ_ _).hom =
      (map φ).hom
  sig_assoc : ∀ {a b c d e f : ℕ} {A : FPModN R a} {B : FPModN R b} {C : FPModN R c}
    {D : FPModN R d} {E : FPModN R e} {F : FPModN R f}
    (iA : A.M →ₗ[R] B.M) (pC : B.M →ₗ[R] C.M) (jB : B.M →ₗ[R] D.M)
    (pF : D.M →ₗ[R] F.M) (iC : C.M →ₗ[R] F.M) (pE : F.M →ₗ[R] E.M)
    (hAB : ShortExact iA pC) (hAD : ShortExact (jB ∘ₗ iA) pF) (hCF : ShortExact iC pE)
    (hBD : ShortExact jB (pE ∘ₗ pF)), pF ∘ₗ jB = iC ∘ₗ pC →
    (sig hAD).hom ≫ (𝟙 _ ⊗ₘ (sig hCF).hom) =
      (sig hBD).hom ≫ ((sig hAB).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom
  sig_comm : ∀ {a c : ℕ} (A : FPModN R a) (C : FPModN R c),
    (sig (B := prodMod A C) (splitSE (P1 := A.M) (Q0 := C.M))).hom ≫ (β_ (obj A) (obj C)).hom =
      (sig (B := prodMod A C) (splitSE' (A' := A.M) (A'' := C.M))).hom

/-- **`det` is a determinant functor.** -/
def detData : DetData R (GrLine R) where
  obj A := detGr A.M A.hr
  map e := detGrMap _ _ e
  map_refl A := detGrMap_refl A.hr
  map_trans e e' := detGrMap_trans _ _ _ e e'
  sig h := sigma h _ _ _
  sig_natural h h' eA eB eC hi hπ := sigma_natural h h' _ _ _ _ _ _ eA eB eC hi hπ
  zero := zeroGr
  sig_right φ := sigma_right φ _ _
  sig_left φ := sigma_left φ _ _
  sig_assoc iA pC jB pF iC pE hAB hAD hCF hBD hcomm :=
    sigma_assoc iA pC jB pF iC pE hAB hAD hCF hBD hcomm _ _ _ _ _ _
  sig_comm A C := sigma_comm A.hr C.hr (prodMod A C).hr

end ArithCoh.Deligne
