module

public import RequestProject.BaseLinear.SchemeAction
public import RequestProject.BaseLinear.ProjectiveModel
public import RequestProject.Curves.RelativeCurve
public import RequestProject.Arith.CodifferentDuality

/-!
# Round 4D (VI–VII): geometric `𝓞_K`-models and comparison with the Round-4C `ℤ`-models

**Torsion-freeness from flatness.**  `flat_ΓR_of_flat`: if `f : X → Spec R` is flat, then
`Γ(U, 𝒪_X)` is a flat `R`-module (through `baseHom f`) for every affine open `U`; over a Dedekind
domain it is therefore torsion-free (`isTorsionFree_ΓR_of_flat`).  This makes `H⁰` of the
`R`-linear Čech complex `R`-torsion-free (`cechComplexR_H0_torsionFree`).

**Finite projective geometric models.**  Over a Dedekind domain `R`,
`exists_projectiveGeomModel`: if `H⁰(X, L)` and `H¹(X, L)` (Mathlib's sheaf cohomology with its
canonical `R`-module structure, `HR`) are finite `R`-modules and the rings `Γ(Uᵢ, 𝒪_X)` are
`R`-torsion-free, the `R`-linear Čech complex has a finite projective model.

**(B9) The `𝓞_K`-model.**  For a number field `K` and a scheme `X` over `Spec 𝓞_K`:
`OKGeomModel φ L 𝔘 := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)`, i.e. a two-term complex
of finite projective `𝓞_K`-modules with an `𝓞_K`-linear quasi-isomorphism to the actual Čech
complex; `exists_OKGeomModel` (input: `H⁰`, `H¹` finite over `𝓞_K` — the C7 input in its
`𝓞_K`-form); `OKGeomModel.H0_sheaf`, `OKGeomModel.H1_sheaf`: `ker d ≃ₗ[𝓞_K] H⁰(X, L)` and
`coker d ≃ₗ[𝓞_K] H¹(X, L)` (torsion included).  `finite_int_of_finite_OK`: the Round-4C
`ℤ`-finiteness hypotheses follow from the `𝓞_K`-finiteness ones.

**(VII) Restriction of scalars.**  `FiniteProjectiveModel.toFiniteFreeModel`: every finite
projective `𝓞_K`-model, with scalars restricted to `ℤ`, *is* a Round-4C finite free model (terms
finite free over `ℤ` by `free_int_of_projective`); `OKGeomModel.toGeomModel`.  **(B10)**
`okModel_cmpEquiv_eq_Z`: the `𝓞_K`-comparison equivalences on compact cohomology are the
Round-4C `ℤ`-comparison equivalences, and `okModel_compactCone_equiv`: the compact cohomology of an
`𝓞_K`-model is canonically the compact cohomology of any old `ℤ`-model.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits NumberField
  ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh

/-! ### Restriction of homotopies -/

section RestrictScalars

variable {R : Type*} [CommRing R] {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [AddCommGroup P1]
  [AddCommGroup Q0] [AddCommGroup Q1] [Module R P0] [Module R P1] [Module R Q0] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The underlying `ℤ`-linear homotopy of an `R`-linear homotopy. -/
def TwoTermHomotopy.restrictZ {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    TwoTermHomotopy f.restrictZ g.restrictZ where
  h := H.h.restrictScalars ℤ
  h0 := by ext x; exact congrArg (fun k => k x) H.h0
  h1 := by ext x; exact congrArg (fun k => k x) H.h1

end RestrictScalars

/-- A module which is flat over a Dedekind domain is torsion-free. -/
theorem isTorsionFree_of_flat_dedekind {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Flat R M] : Module.IsTorsionFree R M := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← IsDedekindDomain.flat_iff_torsion_eq_bot]
  infer_instance

/-- Torsion-freeness descends along injective linear maps. -/
theorem isTorsionFree_of_injective {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.IsTorsionFree R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) : Module.IsTorsionFree R M :=
  ⟨fun r hr a b hab => hg ((Module.IsTorsionFree.isSMulRegular hr)
    (by simp only [← map_smul]; exact congrArg g hab))⟩

end ArithCoh

namespace ArithCoh.Curves

/-! ### Torsion-freeness from flatness -/

section Flat

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- **Flatness gives flat section rings.** If `f : X → Spec R` is flat, `Γ(U, 𝒪_X)` is a flat
`R`-module (through `baseHom f`) for every affine open `U`. -/
theorem flat_ΓR_of_flat (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] {U : X.Opens}
    (hU : IsAffineOpen U) : Module.Flat R (ΓR (baseHom f) U) := by
  have hφ := HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  have e : baseSecHom (baseHom f) U = (f.appLE ⊤ U (by simp)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
    ext r
    simp only [baseSecHom, baseHom, resO, RingHom.comp_apply, Scheme.Hom.appLE]
    rfl
  have hiso : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.Flat :=
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have := RingHom.Flat.comp hiso hφ
  rw [← e] at this
  exact this

/-- **Torsion-freeness from flatness** (over a Dedekind base). -/
theorem isTorsionFree_ΓR_of_flat [IsDedekindDomain R] (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    {U : X.Opens} (hU : IsAffineOpen U) : Module.IsTorsionFree R (ΓR (baseHom f) U) := by
  haveI := flat_ΓR_of_flat f hU
  exact isTorsionFree_of_flat_dedekind

end Flat

/-! ### Finite projective models of the `R`-linear Čech complex -/

section Dedekind

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤)) {L : X.Modules}
  {𝔘 : FiniteAffineCover X}

/-- `H⁰` of the `R`-linear Čech complex is `R`-torsion-free if the rings `Γ(Uᵢ, 𝒪_X)` are (the
local frames embed `H⁰` into `∏ Γ(Uᵢ, 𝒪_X)`, `R`-linearly). -/
theorem cechComplexR_H0_torsionFree (A : LineBundleAtlas L 𝔘)
    (htf : ∀ i, Module.IsTorsionFree R (ΓR φ (𝔘.U i))) :
    Module.IsTorsionFree R (TwoTermH0 (cechComplexR φ L 𝔘)) := by
  haveI := htf
  refine isTorsionFree_of_injective ((frameC0R φ A).toLinearMap ∘ₗ (LinearMap.ker _).subtype) ?_
  exact (frameC0R φ A).injective.comp Subtype.val_injective

/-- **Existence of finite projective geometric models** over a Dedekind domain `R`: given finite
`H⁰(X, L)`, `H¹(X, L)` over `R` (with their canonical `R`-module structures) and `R`-torsion-free
section rings on the cover. -/
theorem exists_projectiveGeomModel [IsDedekindDomain R] (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite R (HR φ L 0)) (h1 : Module.Finite R (HR φ L 1))
    (htf : ∀ i, Module.IsTorsionFree R (ΓR φ (𝔘.U i))) :
    Nonempty (FiniteProjectiveModel R (cechComplexR φ L 𝔘)) :=
  exists_finiteProjectiveModel (Module.Finite.equiv (cechComplexR_H0_sheaf φ L 𝔘).symm)
    (cechComplexR_H0_torsionFree φ A htf) (Module.Finite.equiv (cechComplexR_H1_sheaf φ A).symm)

end Dedekind

/-! ### (B9) The geometric `𝓞_K`-model -/

section OK

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} (φ : 𝓞 K →+* Γ(X, ⊤))
  (L : X.Modules) (𝔘 : FiniteAffineCover X)

/-- **(B9) `OKGeomModel X L U`**: a two-term complex `P⁰ → P¹` of finite projective
`𝓞_K`-modules together with an `𝓞_K`-linear quasi-isomorphism to the actual (`𝓞_K`-linear)
Čech complex of `L` on `𝔘`. -/
abbrev OKGeomModel : Type 1 := FiniteProjectiveModel (𝓞 K) (cechComplexR φ L 𝔘)

variable {L 𝔘}

/-- **(B9) Existence of the geometric `𝓞_K`-model**, from the C7 input in its `𝓞_K`-form
(`H⁰(X, L)`, `H¹(X, L)` finite over `𝓞_K`) and `𝓞_K`-torsion-free section rings on the cover
(supplied by flatness, `isTorsionFree_ΓR_of_flat`). -/
theorem exists_OKGeomModel (A : LineBundleAtlas L 𝔘) (h0 : Module.Finite (𝓞 K) (HR φ L 0))
    (h1 : Module.Finite (𝓞 K) (HR φ L 1))
    (htf : ∀ i, Module.IsTorsionFree (𝓞 K) (ΓR φ (𝔘.U i))) : Nonempty (OKGeomModel φ L 𝔘) :=
  exists_projectiveGeomModel φ A h0 h1 htf

variable {φ} in
/-- For every `𝓞_K`-model, `ker(P⁰ → P¹) ≃ₗ[𝓞_K] H⁰(X, L)`. -/
def OKGeomModel.H0_sheaf (M : OKGeomModel φ L 𝔘) : TwoTermH0 M.d ≃ₗ[𝓞 K] HR φ L 0 :=
  M.H0_equiv.trans (cechComplexR_H0_sheaf φ L 𝔘)

variable {φ} in
/-- For every `𝓞_K`-model, `coker(P⁰ → P¹) ≃ₗ[𝓞_K] H¹(X, L)`; the torsion of `H¹` is retained. -/
def OKGeomModel.H1_sheaf (A : LineBundleAtlas L 𝔘) (M : OKGeomModel φ L 𝔘) :
    TwoTermH1 M.d ≃ₗ[𝓞 K] HR φ L 1 :=
  M.H1_equiv.trans (cechComplexR_H1_sheaf φ A)

variable (L) in
/-- **The Round-4C `ℤ`-finiteness hypotheses are derived from `𝓞_K`-finiteness.** -/
theorem finite_int_of_finite_OK (j : ℕ) (h : Module.Finite (𝓞 K) (HR φ L j)) :
    Module.Finite ℤ ((modAb L).H' j ⊤) := by
  haveI := h
  haveI : Module.Finite ℤ (HR φ L j) := Module.Finite.trans (𝓞 K) _
  let e : HR φ L j ≃+ (modAb L).H' j ⊤ := { Equiv.refl _ with map_add' := fun _ _ => rfl }
  exact Module.Finite.equiv e.toIntLinearEquiv

end OK

end ArithCoh.Curves

/-! ### (VII) Restriction of scalars to `ℤ` -/

namespace ArithCoh

section RestrictToZ

variable {K : Type} [Field K] [NumberField K] {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1]
  [Module (𝓞 K) C0] [Module (𝓞 K) C1] {δ : C0 →ₗ[𝓞 K] C1}

namespace FiniteProjectiveModel

variable (M : FiniteProjectiveModel (𝓞 K) δ)

/-- The terms of a finite projective `𝓞_K`-model are finite free over `ℤ`
(`free_int_of_projective`). -/
instance freeZ0 : Module.Free ℤ M.P0 := (free_int_of_projective (𝓞 K) M.P0).1
instance finiteZ0 : Module.Finite ℤ M.P0 := (free_int_of_projective (𝓞 K) M.P0).2
instance freeZ1 : Module.Free ℤ M.P1 := (free_int_of_projective (𝓞 K) M.P1).1
instance finiteZ1 : Module.Finite ℤ M.P1 := (free_int_of_projective (𝓞 K) M.P1).2

/-- **(VII.2)** A finite projective `𝓞_K`-model, with scalars restricted to `ℤ`, is a Round-4C
finite free model of the underlying `ℤ`-linear complex. -/
def toFiniteFreeModel : FiniteFreeModel (δ.restrictScalars ℤ) where
  P0 := M.P0
  P1 := M.P1
  d := M.d.restrictScalars ℤ
  toC := M.toC.restrictZ
  quasiIso := (TwoTermHom.isQuasiIso_restrictZ_iff _).2 M.quasiIso

@[simp] lemma toFiniteFreeModel_d : M.toFiniteFreeModel.d = M.d.restrictScalars ℤ := rfl

variable (N : FiniteProjectiveModel (𝓞 K) δ)

/-- **(B10), comparison maps.** The `𝓞_K`-comparison equivalences on compact cohomology coincide
with the Round-4C `ℤ`-comparison equivalences of the restricted models. -/
theorem cmpEquiv_eq_Z :
    (cmpEquiv0 M N).toLinearMap = (FiniteFreeModel.cmpEquiv0 M.toFiniteFreeModel
        N.toFiniteFreeModel).toLinearMap ∧
      (cmpEquiv1 M N).toLinearMap = (FiniteFreeModel.cmpEquiv1 M.toFiniteFreeModel
        N.toFiniteFreeModel).toLinearMap ∧
      (cmpEquiv2 M N).toLinearMap = (FiniteFreeModel.cmpEquiv2 M.toFiniteFreeModel
        N.toFiniteFreeModel).toLinearMap := by
  obtain ⟨h0, h1, h2⟩ := FiniteFreeModel.cmp_eq_of_over M.toFiniteFreeModel N.toFiniteFreeModel
    (projectiveModel_comparison M N).restrictZ (projectiveModel_comparison_spec M N).some.restrictZ
  have e0 : (cmpEquiv0 M N).toLinearMap = (projectiveModel_comparison M N).restrictZ.cmp0 := rfl
  have e1 : (cmpEquiv1 M N).toLinearMap = (projectiveModel_comparison M N).restrictZ.cmp1 := rfl
  have e2 : (cmpEquiv2 M N).toLinearMap = (projectiveModel_comparison M N).restrictZ.cmp2 := rfl
  exact ⟨by rw [e0, h0], by rw [e1, h1], by rw [e2, h2]⟩

end FiniteProjectiveModel

end RestrictToZ

end ArithCoh

namespace ArithCoh.Curves

section OKtoZ

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {φ : 𝓞 K →+* Γ(X, ⊤)}
  {L : X.Modules} {𝔘 : FiniteAffineCover X}

/-- **(VII)** The Round-4C finite free `ℤ`-model underlying an `𝓞_K`-model. -/
def OKGeomModel.toGeomModel (M : OKGeomModel φ L 𝔘) : GeomModel L 𝔘 :=
  M.toFiniteFreeModel

/-- The arithmetic cohomology of the restricted model is the compact cohomology of the
`𝓞_K`-model, with no change (`rfl`). -/
theorem OKGeomModel.toGeomModel_Har (M : OKGeomModel φ L 𝔘) :
    H0arGeom M.toGeomModel = H0cmp (M.d.restrictScalars ℤ) ∧
      H1arGeom M.toGeomModel = H1cmp (M.d.restrictScalars ℤ) ∧
      H2arGeom M.toGeomModel = H2cmp (M.d.restrictScalars ℤ) := ⟨rfl, rfl, rfl⟩

/-- **(B10)** The compact cohomology computed from an `𝓞_K`-model `M` is canonically the
compact cohomology computed from any Round-4C `ℤ`-model `M'`: the equivalences are the Round-4C
comparison equivalences, and every `ℤ`-chain map from `M` to `M'` over the Čech complex induces
them.  Hence no existing arithmetic cohomology calculation changes. -/
theorem okModel_compactCone_equiv (M : OKGeomModel φ L 𝔘) (M' : GeomModel L 𝔘) :
    ∃ e0 : H0cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H0arGeom M',
    ∃ e1 : H1cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H1arGeom M',
    ∃ e2 : H2cmp (M.d.restrictScalars ℤ) ≃ₗ[ℤ] H2arGeom M',
      e0 = FiniteFreeModel.cmpEquiv0 M.toGeomModel M' ∧
      e1 = FiniteFreeModel.cmpEquiv1 M.toGeomModel M' ∧
      e2 = FiniteFreeModel.cmpEquiv2 M.toGeomModel M' ∧
      ∀ u : TwoTermHom (M.d.restrictScalars ℤ) M'.d,
        TwoTermHomotopy (M'.toC.comp u) M.toGeomModel.toC →
          u.cmp0 = e0.toLinearMap ∧ u.cmp1 = e1.toLinearMap ∧ u.cmp2 = e2.toLinearMap :=
  ⟨_, _, _, rfl, rfl, rfl, fun u H => FiniteFreeModel.cmp_eq_of_over M.toGeomModel M' u H⟩

end OKtoZ

/-! ### The principal geometric construction for relative curves -/

namespace ProperFlatRelativeCurve

variable {K : Type} [Field K] [NumberField K] (C : ProperFlatRelativeCurve K)
  {L : C.X.Modules} {𝔘 : FiniteAffineCover C.X}

/-- The section rings of a proper flat relative curve over affine opens are `𝓞_K`-torsion-free
(this is where flatness is used). -/
theorem isTorsionFree_ΓR {U : C.X.Opens} (hU : IsAffineOpen U) :
    Module.IsTorsionFree (𝓞 K) (ΓR (baseHom C.f) U) := by
  haveI := C.flat
  exact isTorsionFree_ΓR_of_flat C.f hU

/-- **(B9) for relative curves.** For a proper flat relative curve `f : X → Spec 𝓞_K`, an
invertible sheaf `L` trivialised on a finite affine cover `𝔘`, and the C7 input in its `𝓞_K`-form
(`H⁰(X, L)`, `H¹(X, L)` finite over `𝓞_K`), there is an `𝓞_K`-linear finite projective model
`P_L → Č(𝔘, L)` with `ker ≃ₗ[𝓞_K] H⁰(X, L)` and `coker ≃ₗ[𝓞_K] H¹(X, L)`.  Of the curve
hypotheses only flatness (torsion-freeness) is used here; properness gives separatedness for the
Round-4C vanishing statements, and `relDimOne` is not used. -/
theorem curve_OKModel (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0))
    (h1 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1)) :
    ∃ M : OKGeomModel (baseHom C.f) L 𝔘, Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom C.f) L 1) :=
  let M := Classical.choice (exists_OKGeomModel (baseHom C.f) A h0 h1
    fun i => C.isTorsionFree_ΓR (𝔘.isAffine i))
  ⟨M, ⟨OKGeomModel.H0_sheaf M⟩, ⟨OKGeomModel.H1_sheaf A M⟩⟩

/-- The chosen `𝓞_K`-model `P_L` of a line bundle on a relative curve. -/
def curveOKModel (A : LineBundleAtlas L 𝔘) (h0 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0))
    (h1 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1)) : OKGeomModel (baseHom C.f) L 𝔘 :=
  Classical.choice (exists_OKGeomModel (baseHom C.f) A h0 h1
    fun i => C.isTorsionFree_ΓR (𝔘.isAffine i))

/-- The Round-4C model obtained from the `𝓞_K`-model, using only the `𝓞_K`-finiteness input:
the `ℤ`-finiteness hypotheses of `curve_finiteModel` are derived. -/
theorem curve_finiteModel_of_OK (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 0))
    (h1 : Module.Finite (𝓞 K) (HR (baseHom C.f) L 1)) :
    ∃ M : GeomModel L 𝔘, Nonempty (TwoTermH0 M.d ≃+ (modAb L).H' 0 ⊤) ∧
      Nonempty (TwoTermH1 M.d ≃+ (modAb L).H' 1 ⊤) :=
  C.curve_finiteModel A (finite_int_of_finite_OK (baseHom C.f) L 0 h0)
    (finite_int_of_finite_OK (baseHom C.f) L 1 h1)

end ProperFlatRelativeCurve

end ArithCoh.Curves
