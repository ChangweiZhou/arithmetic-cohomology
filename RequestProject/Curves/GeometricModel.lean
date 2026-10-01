module

public import RequestProject.Curves.LineBundleCech
public import RequestProject.Curves.FiniteFreeModel

/-!
# Round 4C: from `(X, L, 𝔘)` to a finite free model and arithmetic cohomology

For a scheme `X`, an `𝒪_X`-module `L` and a finite affine cover `𝔘`:

* `cechComplex L 𝔘 : C⁰(𝔘, L) → Ž¹(𝔘, L)`: the **actual Čech complex** of the sheaf `L`, as a
  two-term `ℤ`-linear complex (cochains → cocycles).  Its terms are sections of `L`, not finite.
* `cechComplex_H0_sheaf`, `cechComplex_H1_sheaf`: its `H⁰`, `H¹` are the actual sheaf cohomology
  groups `H⁰(X, L)`, `H¹(X, L)` (C5 + C2; for `H¹` a line-bundle atlas on `𝔘` is used).
* `GeomModel L 𝔘`: finite free two-term models of `cechComplex L 𝔘` (C8 structure).
* **(C8, geometric)** `exists_geomModel`: given a line-bundle atlas, if `H⁰(X, L)` and `H¹(X, L)`
  are finitely generated abelian groups and the rings `Γ(𝔘ᵢ, 𝒪_X)` have no `ℤ`-torsion, a model
  exists.  The finiteness of the actual sheaf cohomology is an explicit hypothesis here: it is the
  coherence theorem for proper morphisms, which Mathlib does not have (see the report).
* `geomModel_H0_equiv`, `geomModel_H1_equiv`: `ker d ≃ H⁰(X, L)` and `coker d ≃ H¹(X, L)` for every
  model; torsion in `H¹` is retained.
* **(C9)** `H0arGeom`, `H1arGeom`, `H2arGeom`: `H^i_ar(X, L) := H^i_cmp(P_L)` for a model `P_L`;
  `arithCohomology_model_independent`: the canonical comparison equivalences between any two
  models, induced by every comparison quasi-isomorphism over the Čech complex, with coherence.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

/-! ### Additive maps as `ℤ`-linear two-term complexes -/

section IntLinear

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)

/-- `ker` of `f` as a `ℤ`-linear map is the additive kernel. -/
def kerIntEquiv : TwoTermH0 f.toIntLinearMap ≃+ f.ker where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- `coker` of `f` as a `ℤ`-linear map is the additive cokernel. -/
def cokerIntEquiv : TwoTermH1 f.toIntLinearMap ≃+ (B ⧸ f.range) :=
  QuotientAddGroup.quotientAddEquivOfEq (by ext; simp)

lemma isTorsionFree_int_of {M : Type*} [AddCommGroup M]
    (h : ∀ n : ℤ, n ≠ 0 → ∀ m : M, n • m = 0 → m = 0) : Module.IsTorsionFree ℤ M :=
  ⟨fun r hr a b hab => by
    have hab' : r • a = r • b := hab
    have := h r hr.ne_zero (a - b) (by rw [smul_sub, hab', sub_self])
    exact sub_eq_zero.1 this⟩

lemma eq_zero_of_isTorsionFree_int {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    {n : ℤ} (hn : n ≠ 0) {m : M} (h : n • m = 0) : m = 0 :=
  (Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hn)) (h.trans (smul_zero n).symm)

end IntLinear

/-! ### The actual Čech complex of `L` -/

variable {X : Scheme.{u}} (L : X.Modules) (𝔘 : FiniteAffineCover X)

/-- **The actual Čech complex** `C⁰(𝔘, L) → Ž¹(𝔘, L)` of the sheaf `L`, as a two-term
`ℤ`-linear complex. -/
def cechComplex :
    CechC0 (X := X.toTopCat) (modAb L) 𝔘.U →ₗ[ℤ] cechZ1 (X := X.toTopCat) (modAb L) 𝔘.U :=
  (cechD0Z (X := X.toTopCat) (modAb L) 𝔘.U).toIntLinearMap

/-- `H⁰` of the actual Čech complex is the actual sheaf `H⁰(X, L)`. -/
def cechComplex_H0_sheaf : TwoTermH0 (cechComplex L 𝔘) ≃+ (modAb L).H' 0 ⊤ :=
  (kerIntEquiv _).trans (cover_cechH0_equiv 𝔘).symm

/-- `H¹` of the actual Čech complex is the actual sheaf `H¹(X, L)`, for `L` trivialised on `𝔘`. -/
def cechComplex_H1_sheaf {L : X.Modules} {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘) :
    TwoTermH1 (cechComplex L 𝔘) ≃+ (modAb L).H' 1 ⊤ :=
  (cokerIntEquiv _).trans (cover_cechH1_equiv 𝔘 A)

/-- **Finite free models** of the pair `(X, L)` on the cover `𝔘`: finite free two-term complexes
with a quasi-isomorphism to the actual Čech complex. -/
abbrev GeomModel : Type _ := FiniteFreeModel (cechComplex L 𝔘)

variable {L 𝔘}

/-- `H⁰` of the Čech complex has no `ℤ`-torsion if the rings `Γ(𝔘ᵢ, 𝒪_X)` have none. -/
theorem cechComplex_H0_torsionFree (A : LineBundleAtlas L 𝔘)
    (htf : ∀ i, Module.IsTorsionFree ℤ Γ(X, 𝔘.U i)) :
    Module.IsTorsionFree ℤ (TwoTermH0 (cechComplex L 𝔘)) := by
  refine isTorsionFree_int_of fun n hn x hx => ?_
  apply Subtype.ext
  funext i
  have hxi : n • ((x : CechC0 (X := X.toTopCat) (modAb L) 𝔘.U) i) = 0 :=
    congrFun (congrArg Subtype.val hx) i
  have : (A i).e (𝔘.U i) le_rfl ((x : CechC0 (X := X.toTopCat) (modAb L) 𝔘.U) i) = 0 := by
    haveI := htf i
    refine eq_zero_of_isTorsionFree_int hn ?_
    rw [← map_zsmul, hxi, map_zero]
  exact ((A i).e (𝔘.U i) le_rfl).map_eq_zero_iff.1 this

/-- **(C8), geometric form.** Let `L` have a line-bundle atlas on the finite affine cover `𝔘`.
If the actual sheaf cohomology groups `H⁰(X, L)`, `H¹(X, L)` are finitely generated and the rings
`Γ(𝔘ᵢ, 𝒪_X)` are `ℤ`-torsion-free, there is a finite free two-term model `P_L` of the actual Čech
complex. -/
theorem exists_geomModel (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤))
    (htf : ∀ i, Module.IsTorsionFree ℤ Γ(X, 𝔘.U i)) : Nonempty (GeomModel L 𝔘) :=
  exists_finiteFreeModel
    (Module.Finite.equiv (cechComplex_H0_sheaf L 𝔘).symm.toIntLinearEquiv)
    (cechComplex_H0_torsionFree A htf)
    (Module.Finite.equiv (cechComplex_H1_sheaf A).symm.toIntLinearEquiv)

/-- For every model, `ker(P⁰ → P¹) ≃ H⁰(X, L)` (actual sheaf cohomology). -/
def geomModel_H0_equiv (M : GeomModel L 𝔘) : TwoTermH0 M.d ≃+ (modAb L).H' 0 ⊤ :=
  (LinearEquiv.ofBijective M.toC.H0map M.quasiIso.1).toAddEquiv.trans (cechComplex_H0_sheaf L 𝔘)

/-- For every model, `coker(P⁰ → P¹) ≃ H¹(X, L)` (actual sheaf cohomology, torsion included). -/
def geomModel_H1_equiv (A : LineBundleAtlas L 𝔘) (M : GeomModel L 𝔘) :
    TwoTermH1 M.d ≃+ (modAb L).H' 1 ⊤ :=
  (LinearEquiv.ofBijective M.toC.H1map M.quasiIso.2).toAddEquiv.trans (cechComplex_H1_sheaf A)

/-! ### Arithmetic cohomology of `(X, L)` (C9) -/

/-- `H⁰_ar(X, L)` computed from the finite free model `M`. -/
abbrev H0arGeom (M : GeomModel L 𝔘) : Type _ := H0cmp (M.d.restrictScalars ℤ)
/-- `H¹_ar(X, L)` computed from the finite free model `M`. -/
abbrev H1arGeom (M : GeomModel L 𝔘) : Type _ := H1cmp (M.d.restrictScalars ℤ)
/-- `H²_ar(X, L)` computed from the finite free model `M`. -/
abbrev H2arGeom (M : GeomModel L 𝔘) : Type _ := H2cmp (M.d.restrictScalars ℤ)

/-- A chosen finite free model (exists by C8 under its hypotheses). -/
def chosenGeomModel (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤))
    (htf : ∀ i, Module.IsTorsionFree ℤ Γ(X, 𝔘.U i)) : GeomModel L 𝔘 :=
  Classical.choice (exists_geomModel A h0 h1 htf)

/-- **(C9) Model independence.** For any two finite free models `M`, `M'` of `(X, L)` on `𝔘`, the
comparison quasi-isomorphism gives equivalences `H^i_ar` computed from `M` `≃` computed from `M'`
(`i = 0, 1, 2`); every chain map `u : M → M'` over the Čech complex induces exactly these maps; and
the equivalences are coherent (identity, composition). -/
theorem arithCohomology_model_independent (M M' M'' : GeomModel L 𝔘) :
    (Function.Bijective (FiniteFreeModel.cmpEquiv0 M M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv1 M M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv2 M M')) ∧
    (∀ u : TwoTermHom M.d M'.d, TwoTermHomotopy (M'.toC.comp u) M.toC →
      u.cmp0 = (FiniteFreeModel.cmpEquiv0 M M').toLinearMap ∧
      u.cmp1 = (FiniteFreeModel.cmpEquiv1 M M').toLinearMap ∧
      u.cmp2 = (FiniteFreeModel.cmpEquiv2 M M').toLinearMap) ∧
    ((FiniteFreeModel.cmpEquiv1 M' M'').toLinearMap ∘ₗ (FiniteFreeModel.cmpEquiv1 M M').toLinearMap =
      (FiniteFreeModel.cmpEquiv1 M M'').toLinearMap) ∧
    (FiniteFreeModel.cmpEquiv1 M M).toLinearMap = LinearMap.id :=
  ⟨⟨(FiniteFreeModel.cmpEquiv0 M M').bijective, (FiniteFreeModel.cmpEquiv1 M M').bijective,
      (FiniteFreeModel.cmpEquiv2 M M').bijective⟩,
    fun u H => FiniteFreeModel.cmp_eq_of_over M M' u H,
    (FiniteFreeModel.cmpEquiv_trans M M' M'').2.1, (FiniteFreeModel.cmpEquiv_refl M).2.1⟩

end ArithCoh.Curves
