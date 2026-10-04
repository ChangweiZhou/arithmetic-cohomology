module

public import RequestProject.SerreLambda.ExtConormalRestriction
public import RequestProject.SerreLambda.ExtAffineTildeUnit

/-! The actual coefficient restriction on top Ext, with its genuine quotient
action, and its affine sheaf realization. The sheaf square is obtained from
the already proved square on every Ext class by adjunction and naturality.
Neither the Ext restriction nor its sheaf realization is defined by the
conormal comparison. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section Affine

variable {R T : CommRingCat.{0}} (β : R ⟶ T)
  {M M' : ModuleCat.{0} R} {N N' : ModuleCat.{0} T}

/-- The genuine extension/restriction adjoint of a coefficient morphism. -/
def affineCoefficientLinearization
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N) :
    (ModuleCat.extendScalars β.hom).obj M ⟶ N :=
  ((ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv M N).symm k

/-- The adjoint retains exactly the given coefficient morphism at the unit. -/
theorem affineCoefficientLinearization_unit
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N) :
    (ModuleCat.extendRestrictScalarsAdj β.hom).unit.app M ≫
      (ModuleCat.restrictScalars β.hom).map (affineCoefficientLinearization β k) = k :=
  ((ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv M N).apply_symm_apply k

/-- Adjoint linearization takes a genuine coefficient square to a tensor square. -/
theorem affineCoefficientLinearization_square
    (u : M ⟶ M') (v : N ⟶ N')
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N)
    (k' : M' ⟶ (ModuleCat.restrictScalars β.hom).obj N')
    (h : u ≫ k' = k ≫ (ModuleCat.restrictScalars β.hom).map v) :
    (ModuleCat.extendScalars β.hom).map u ≫ affineCoefficientLinearization β k' =
      affineCoefficientLinearization β k ≫ v :=
  (ModuleCat.extendRestrictScalarsAdj β.hom).homEquiv_naturality_right_square
    u k' k v h

/-- Actual sheaf restriction induced by a coefficient morphism, using the
existing affine tilde/pullback comparison and the extension adjunction. -/
def affineTildeCoefficientMap
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N) :
    (Scheme.Modules.pullback (Spec.map β)).obj (tilde M) ⟶ tilde N :=
  (affineTildePullbackIso β).hom.app M ≫
    (tilde.functor T).map (affineCoefficientLinearization β k)

/-- Its actual geometric unit is precisely the original coefficient map. -/
theorem affineTildeCoefficientMap_unit
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N) :
    affineTildeGeometricUnit β M ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map
        (affineTildeCoefficientMap β k) ≫
      (ModuleCat.restrictScalars β.hom).map (tilde.isoTop N).inv = k := by
  let F := ModuleCat.restrictScalars β.hom
  let G := moduleSpecΓFunctor (R := T)
  let κ := affineCoefficientLinearization β k
  have hn := (tilde.toTildeΓNatIso (R := T)).inv.naturality κ
  change G.map ((tilde.functor T).map κ) ≫ (tilde.isoTop N).inv =
    (tilde.isoTop ((ModuleCat.extendScalars β.hom).obj M)).inv ≫ κ at hn
  change affineTildeGeometricUnit β M ≫ (G ⋙ F).map
      ((affineTildePullbackIso β).hom.app M ≫ (tilde.functor T).map κ) ≫
        F.map (tilde.isoTop N).inv = k
  rw [Functor.map_comp, Category.assoc]
  change affineTildeGeometricUnit β M ≫ (G ⋙ F).map
      ((affineTildePullbackIso β).hom.app M) ≫
    (F.map (G.map ((tilde.functor T).map κ)) ≫ F.map (tilde.isoTop N).inv) = k
  rw [← Functor.map_comp, hn, Functor.map_comp]
  have hu := affineTildePullbackIso_unit β M
  simpa only [Category.assoc] using
    (congrArg (fun a => a ≫ F.map κ) hu).trans
      (affineCoefficientLinearization_unit β k)

/-- A square of actual coefficient morphisms gives the square of actual
pullback sheaf morphisms; the proof uses only the existing affine naturality. -/
theorem affineTildeCoefficientMap_square
    (u : M ⟶ M') (v : N ⟶ N')
    (k : M ⟶ (ModuleCat.restrictScalars β.hom).obj N)
    (k' : M' ⟶ (ModuleCat.restrictScalars β.hom).obj N')
    (h : u ≫ k' = k ≫ (ModuleCat.restrictScalars β.hom).map v) :
    (Scheme.Modules.pullback (Spec.map β)).map ((tilde.functor R).map u) ≫
        affineTildeCoefficientMap β k' =
      affineTildeCoefficientMap β k ≫ (tilde.functor T).map v := by
  have hlin := affineCoefficientLinearization_square β u v k k' h
  have hnat :
      (Scheme.Modules.pullback (Spec.map β)).map ((tilde.functor R).map u) ≫
          (affineTildePullbackIso β).hom.app M' =
        (affineTildePullbackIso β).hom.app M ≫
          (tilde.functor T).map ((ModuleCat.extendScalars β.hom).map u) :=
    (affineTildePullbackIso β).hom.naturality u
  dsimp only [affineTildeCoefficientMap]
  rw [← Category.assoc, hnat]
  rw [Category.assoc, ← Functor.map_comp, hlin, Functor.map_comp, ← Category.assoc]

end Affine

section Equations

variable {B S : Type} [CommRing B] [CommRing S] {n : ℕ}

/-- The actual top Ext module with the quotient action descended from its
ambient action through the annihilating equation ideal. -/
def equationTopExtModule (f : Fin n → B) : ModuleCat.{0} (B ⧸ familyIdeal f) := by
  letI : Module (B ⧸ familyIdeal f)
      (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
    quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
  exact ModuleCat.of (B ⧸ familyIdeal f)
    (Ext (equationSyzygy f 0) (ModuleCat.of B B) n)

/-- The actual dual of the top exterior power of the conormal module. -/
def equationDualConormalModule (f : Fin n → B) : ModuleCat.{0} (B ⧸ familyIdeal f) :=
  ModuleCat.of (B ⧸ familyIdeal f)
    (Module.Dual (B ⧸ familyIdeal f) (⋀[B ⧸ familyIdeal f]^n (familyIdeal f).Cotangent))

/-- The already proved quotient-linear Ext/conormal comparison as a module iso. -/
def equationExtConormalModuleIso (f : Fin n → B) (hf : RegularEquationFamily n f) :
    equationTopExtModule f ≅ equationDualConormalModule f := by
  letI : Module (B ⧸ familyIdeal f)
      (Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :=
    quotientExtModule (familyIdeal f) (ModuleCat.of B B) n
  exact (equationExtConormalEquiv f hf).toModuleIso

/-- Quotient semilinearity of the actual exact-functor Ext restriction.
Surjectivity of the quotient map reduces it to its proved ambient semilinearity. -/
def equationExtQuotientRestriction (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) :
    equationTopExtModule f →ₛₗ[equationQuotientCoeffMap ρ f]
      equationTopExtModule (ρ ∘ f) where
  toFun := equationExtRestriction ρ hρ f
  map_add' := (equationExtRestriction ρ hρ f).map_add
  map_smul' a e := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact equationExtRestriction_smul ρ hρ f r e

/-- Forgetting the quotient scalar packaging gives the same actual Ext map. -/
@[simp] theorem equationExtQuotientRestriction_apply
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (e : equationTopExtModule f) :
    equationExtQuotientRestriction ρ hρ f e = equationExtRestriction ρ hρ f e := rfl

/-- The actual Ext restriction as a morphism into restriction of quotient scalars. -/
def equationExtRestrictionHom (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) :
    equationTopExtModule f ⟶ (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).obj
      (equationTopExtModule (ρ ∘ f)) :=
  ModuleCat.semilinearMapAddEquiv _ _ _ (equationExtQuotientRestriction ρ hρ f)

/-- The existing actual dual-conormal coefficient map in the same category. -/
def equationConormalDualRestrictionHom (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) :
    equationDualConormalModule f ⟶
      (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).obj
        (equationDualConormalModule (ρ ∘ f)) :=
  ModuleCat.semilinearMapAddEquiv _ _ _ (equationConormalDualCoeffMap ρ f hf hg)

/-- The full checked local comparison square, now as module morphisms. -/
theorem equationExtConormalModuleIso_restriction
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (hf : RegularEquationFamily n f) :
    (equationExtConormalModuleIso f hf).hom ≫
        equationConormalDualRestrictionHom ρ f hf (equationFamily_regular_of_flat ρ hρ f hf) =
      equationExtRestrictionHom ρ hρ f ≫
        (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
          (equationExtConormalModuleIso (ρ ∘ f)
            (equationFamily_regular_of_flat ρ hρ f hf)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro e
  exact (equationExtConormalEquiv_restriction ρ hρ f hf e).symm

/-- The actual Ext tensor map, obtained by the extension/restriction adjunction. -/
def equationExtBaseChangeMap (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) :
    (ModuleCat.extendScalars (equationQuotientCoeffMap ρ f)).obj (equationTopExtModule f) ⟶
      equationTopExtModule (ρ ∘ f) :=
  affineCoefficientLinearization (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
    (equationExtRestrictionHom ρ hρ f)

/-- The tensor map sends the actual tensor unit to the actual restricted Ext class. -/
theorem equationExtBaseChangeMap_one_tmul
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (e : equationTopExtModule f) :
    equationExtBaseChangeMap ρ hρ f
      ((1 : S ⧸ familyIdeal (ρ ∘ f)) ⊗ₜ[B ⧸ familyIdeal f,equationQuotientCoeffMap ρ f] e) =
        equationExtRestriction ρ hρ f e := by
  have hu := affineCoefficientLinearization_unit
    (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)) (equationExtRestrictionHom ρ hρ f)
  have he := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hu) e
  exact he

/-- The actual sheaf isomorphism induced by the local Ext/conormal comparison. -/
def equationExtConormalTildeIso (f : Fin n → B) (hf : RegularEquationFamily n f) :
    tilde (R := CommRingCat.of (B ⧸ familyIdeal f)) (equationTopExtModule f) ≅
      tilde (R := CommRingCat.of (B ⧸ familyIdeal f)) (equationDualConormalModule f) :=
  (tilde.functor (CommRingCat.of (B ⧸ familyIdeal f))).mapIso
    (equationExtConormalModuleIso f hf)

/-- The actual quotient-coefficient restriction on the Ext tilde sheaf. -/
def equationExtTildeRestriction (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) :
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)))).obj
        (tilde (R := CommRingCat.of (B ⧸ familyIdeal f)) (equationTopExtModule f)) ⟶
      tilde (R := CommRingCat.of (S ⧸ familyIdeal (ρ ∘ f))) (equationTopExtModule (ρ ∘ f)) :=
  affineTildeCoefficientMap (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
    (equationExtRestrictionHom ρ hρ f)

/-- The actual dual-conormal coefficient map realized as a pullback sheaf map. -/
def equationConormalDualTildeRestriction (ρ : B →+* S) (f : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n (ρ ∘ f)) :
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)))).obj
        (tilde (R := CommRingCat.of (B ⧸ familyIdeal f)) (equationDualConormalModule f)) ⟶
      tilde (R := CommRingCat.of (S ⧸ familyIdeal (ρ ∘ f)))
        (equationDualConormalModule (ρ ∘ f)) :=
  affineTildeCoefficientMap (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
    (equationConormalDualRestrictionHom ρ f hf hg)

/-- The genuine geometric Ext restriction has the genuine algebraic Ext
restriction as its unit in the existing affine module coordinates. -/
theorem equationExtTildeRestriction_unit
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) :
    affineTildeGeometricUnit (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
        (equationTopExtModule f) ≫
      (moduleSpecΓFunctor (R := CommRingCat.of (S ⧸ familyIdeal (ρ ∘ f))) ⋙
        ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
          (equationExtTildeRestriction ρ hρ f) ≫
      (ModuleCat.restrictScalars (equationQuotientCoeffMap ρ f)).map
        (tilde.isoTop (R := CommRingCat.of (S ⧸ familyIdeal (ρ ∘ f)))
          (equationTopExtModule (ρ ∘ f))).inv =
      equationExtRestrictionHom ρ hρ f := by
  have hu := affineTildeCoefficientMap_unit
    (M := equationTopExtModule f) (N := equationTopExtModule (ρ ∘ f))
    (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)) (equationExtRestrictionHom ρ hρ f)
  exact hu

/-- The full local square lifted into the actual sheaf category. The Ext
arrow is induced by its own exact-functor restriction, independently of the
conormal comparison; the dual arrow is the existing every-wedge-certified map. -/
theorem equationExtConormalTildeIso_restriction
    (ρ : B →+* S) (hρ : ρ.Flat) (f : Fin n → B) (hf : RegularEquationFamily n f) :
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (equationQuotientCoeffMap ρ f)))).map
        (equationExtConormalTildeIso f hf).hom ≫
      equationConormalDualTildeRestriction ρ f hf (equationFamily_regular_of_flat ρ hρ f hf) =
    equationExtTildeRestriction ρ hρ f ≫
      (equationExtConormalTildeIso (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)).hom := by
  have hs := affineTildeCoefficientMap_square
    (CommRingCat.ofHom (equationQuotientCoeffMap ρ f))
    (equationExtConormalModuleIso f hf).hom
    (equationExtConormalModuleIso (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)).hom
    (equationExtRestrictionHom ρ hρ f)
    (equationConormalDualRestrictionHom ρ f hf (equationFamily_regular_of_flat ρ hρ f hf))
    (equationExtConormalModuleIso_restriction ρ hρ f hf)
  exact hs

end Equations
end ArithCoh.SerreLambda
