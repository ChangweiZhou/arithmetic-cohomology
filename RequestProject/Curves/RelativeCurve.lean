module

public import RequestProject.Curves.GeometricModel
public import RequestProject.Curves.MayerVietorisGeneral

/-!
# Round 4C: proper flat relative curves over `Spec 𝓞_K` and the principal construction

* `ProperFlatRelativeCurve K`: a scheme `X` with a morphism `f : X → Spec 𝓞_K` that is proper and
  flat, all of whose scheme-theoretic fibres have Krull dimension one.  (`f` proper includes
  finite type and separated.)
* `ProperFlatRelativeCurve.isSeparated`: `X` is separated (so C1 applies to it).
* `isTorsionFree_sections_of_flat`: flatness over the characteristic-zero domain `𝓞_K` makes
  `Γ(U, 𝒪_X)` torsion-free as an abelian group for every affine open `U`.  This is where flatness
  is used: it makes `H⁰` of the Čech complex torsion-free, so that `H⁰` can be the kernel of a map
  of free modules.
* **Principal theorem** `curve_finiteModel`: for an invertible sheaf `L` trivialised on a finite
  affine cover `𝔘` of `X`, the actual Čech complex of `L` (built from sections of `L`) has a finite
  free two-term model `P_L` whose `H⁰`, `H¹` are the actual sheaf cohomology groups, **provided**
  `H⁰(X, L)` and `H¹(X, L)` are finitely generated.  The proof of that finiteness (C7, coherence
  of cohomology under proper morphisms) is not available in Mathlib and is a hypothesis of the
  theorem, not a structure field.  `curveH1ar` etc. is the arithmetic cohomology; model
  independence is `arithCohomology_model_independent`.
* `curve_inter_vanishing`, `curve_mayerVietoris_H2`: on such an `X`, `H¹`, `H²` of `L` vanish on
  pairwise intersections of the cover, and `H²` vanishes on unions of two members.

**Hypothesis audit (Round 4D).**
* `proper` is used only to obtain separatedness (`isSeparated`), which is used by
  `curve_inter_vanishing` and `curve_mayerVietoris_H2`.  `curve_finiteModel` does not use it.
* `flat` is used only for torsion-freeness of sections over affine opens
  (`isTorsionFree_sections`; in Round 4D `isTorsionFree_ΓR`, `𝓞_K`-torsion-freeness), which makes
  `H⁰` of the Čech complex torsion-free.
* `relDimOne` is **not used** by any theorem of Rounds 4C/4D (in particular not by the finite-model
  theorems); it is kept for the dualizing-sheaf / Serre-duality stage.
* The `ℤ`-finiteness hypotheses of this file are the Round-4C regression layer.  The principal
  `𝓞_K`-linear statements (`curve_OKModel`, `curve_OK_codifferentDuality` in
  `RequestProject.BaseLinear`) take the C7 input in its `𝓞_K`-form, `Module.Finite (𝓞 K) H^j(X, L)`,
  and derive the `ℤ`-finiteness (`finite_int_of_finite_OK`, `curve_finiteModel_of_OK`).
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

/-- **Torsion-freeness from flatness.** If `f : X → Spec R` is flat with `R` a domain of
characteristic zero, then `Γ(U, 𝒪_X)` has no `ℤ`-torsion for every affine open `U`. -/
theorem isTorsionFree_sections_of_flat (R : CommRingCat.{0}) [IsDomain R] [CharZero R]
    {X : Scheme.{0}} (f : X ⟶ Spec R) [Flat f] {U : X.Opens} (hU : IsAffineOpen U) :
    Module.IsTorsionFree ℤ Γ(X, U) := by
  have hφ := HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
    (by simp)
  set φ := (f.appLE ⊤ U (by simp)).hom
  letI := φ.toAlgebra
  haveI : Module.Flat Γ(Spec R, ⊤) Γ(X, U) := hφ
  let e : Γ(Spec R, ⊤) ≃+* R := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  haveI : IsDomain Γ(Spec R, ⊤) := e.toMulEquiv.isDomain
  refine ⟨fun n hn a b hab => ?_⟩
  have hn0 : n ≠ 0 := hn.ne_zero
  have hA : ((n : Γ(Spec R, ⊤))) ∈ nonZeroDivisors Γ(Spec R, ⊤) := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    have := congrArg e h
    simp only [map_intCast, map_zero, Int.cast_eq_zero] at this
    exact hn0 this
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U)) hA
  have hab' : n • a = n • b := hab
  simpa [Algebra.smul_def, zsmul_eq_mul] using hab'

/-- A **proper flat relative curve** over `Spec 𝓞_K`: `f : X → Spec 𝓞_K` proper (hence of finite
type and separated) and flat, with every scheme-theoretic fibre of Krull dimension one. -/
structure ProperFlatRelativeCurve (K : Type) [Field K] [NumberField K] where
  /-- The total space. -/
  X : Scheme.{0}
  /-- The structure morphism. -/
  f : X ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers K))
  /-- `f` is proper. -/
  proper : IsProper f
  /-- `f` is flat. -/
  flat : Flat f
  /-- Relative dimension one: every fibre has Krull dimension one.  (Not used by the finite-model
  theorems of Rounds 4C/4D; reserved for the dualizing-sheaf / Serre-duality stage.) -/
  relDimOne : ∀ s, topologicalKrullDim (f.fiber s) = 1

namespace ProperFlatRelativeCurve

variable {K : Type} [Field K] [NumberField K] (C : ProperFlatRelativeCurve K)

/-- The total space of a proper relative curve is separated. -/
theorem isSeparated : C.X.IsSeparated := by
  haveI := C.proper
  refine ⟨?_⟩
  rw [show terminal.from C.X = C.f ≫ terminal.from _ from terminal.hom_ext _ _]
  infer_instance

/-- Sections of `𝒪_X` over affine opens of a proper flat relative curve are torsion-free. -/
theorem isTorsionFree_sections {U : C.X.Opens} (hU : IsAffineOpen U) :
    Module.IsTorsionFree ℤ Γ(C.X, U) := by
  haveI := C.flat
  exact isTorsionFree_sections_of_flat _ C.f hU

variable {C} {L : C.X.Modules} {𝔘 : FiniteAffineCover C.X}

/-- **(C2) on a relative curve.** `H¹`, `H²` of `L` vanish on pairwise intersections of a
trivialising finite affine cover. -/
theorem curve_inter_vanishing (A : LineBundleAtlas L 𝔘) (i j : 𝔘.ι) :
    Subsingleton ((modAb L).H' 1 (𝔘.U i ⊓ 𝔘.U j)) ∧
      Subsingleton ((modAb L).H' 2 (𝔘.U i ⊓ 𝔘.U j)) := by
  haveI := C.isSeparated
  exact inter_vanishing A i j

/-- **(C4) on a relative curve.** `H²(𝔘ᵢ ∪ 𝔘ⱼ, L) = 0`. -/
theorem curve_mayerVietoris_H2 (A : LineBundleAtlas L 𝔘) (i j : 𝔘.ι) :
    Subsingleton ((modAb L).H' 2 (𝔘.U i ⊔ 𝔘.U j)) := by
  haveI := C.isSeparated
  exact mayerVietoris_H2_eq_zero_of_isSeparated L (𝔘.isAffine i) (𝔘.isAffine j) (A i) (A j)

/-- **Principal theorem (Round 4C).** Let `X → Spec 𝓞_K` be a proper flat relative curve, `L` an
invertible sheaf on `X` with a trivialisation on each member of a finite affine cover `𝔘`.
Assume `H⁰(X, L)` and `H¹(X, L)` (Mathlib's derived-functor sheaf cohomology) are finitely
generated abelian groups — this is C7, the coherence theorem, which is not in Mathlib.  Then there
is a finite free two-term complex `P_L = [P⁰ → P¹]` with a quasi-isomorphism to the actual Čech
complex of `L` on `𝔘`, and `ker(P⁰ → P¹) ≃ H⁰(X, L)`, `coker(P⁰ → P¹) ≃ H¹(X, L)` (torsion of
`H¹` included).  Of the curve hypotheses only `flat` is used (torsion-freeness of sections); neither
`proper` nor `relDimOne` is used.  The `𝓞_K`-linear version, with the C7 input over `𝓞_K`, is
`curve_OKModel` (Round 4D). -/
theorem curve_finiteModel (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤)) :
    ∃ M : GeomModel L 𝔘, Nonempty (TwoTermH0 M.d ≃+ (modAb L).H' 0 ⊤) ∧
      Nonempty (TwoTermH1 M.d ≃+ (modAb L).H' 1 ⊤) :=
  let M := Classical.choice
    (exists_geomModel A h0 h1 fun i => C.isTorsionFree_sections (𝔘.isAffine i))
  ⟨M, ⟨geomModel_H0_equiv M⟩, ⟨geomModel_H1_equiv A M⟩⟩

/-- The chosen finite free model `P_L` of a line bundle on a relative curve. -/
def curveModel (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤)) :
    GeomModel L 𝔘 :=
  chosenGeomModel A h0 h1 fun i => C.isTorsionFree_sections (𝔘.isAffine i)

/-- `H⁰_ar(X, L) := H⁰_cmp(P_L)`. -/
abbrev curveH0ar (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤)) :=
  H0arGeom (curveModel A h0 h1)

/-- `H¹_ar(X, L) := H¹_cmp(P_L)`. -/
abbrev curveH1ar (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤)) :=
  H1arGeom (curveModel A h0 h1)

/-- `H²_ar(X, L) := H²_cmp(P_L)`. -/
abbrev curveH2ar (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤)) :=
  H2arGeom (curveModel A h0 h1)

/-- **Independence of the chosen model.** For any other finite free model `M` of `(X, L)` on
`𝔘`, the canonical comparison gives `H^i_ar(X, L) ≃ H^i_cmp(M)`, `i = 0, 1, 2`. -/
theorem curveArith_independent (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite ℤ ((modAb L).H' 0 ⊤)) (h1 : Module.Finite ℤ ((modAb L).H' 1 ⊤))
    (M : GeomModel L 𝔘) :
    Function.Bijective (FiniteFreeModel.cmpEquiv0 (curveModel A h0 h1) M) ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv1 (curveModel A h0 h1) M) ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv2 (curveModel A h0 h1) M) :=
  (arithCohomology_model_independent _ M M).1

end ProperFlatRelativeCurve

end ArithCoh.Curves
