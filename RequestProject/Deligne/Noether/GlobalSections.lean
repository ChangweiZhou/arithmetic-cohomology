import RequestProject.Deligne.Noether.ZariskiFibre

/-! # `Γ(X, 𝒪_X) = R` from finiteness and an embedding into `Frac R`

* `globalToCech`: `t ↦ (t|_{Uᵢ})ᵢ`, an injective `R`-linear map `Γ(X, ⊤) → ker(cechComplexR)`
  (sheaf condition).
* `global_finite`: for `X ⊂ ℙᴺ_R` closed, `R` Noetherian, `Γ(X, 𝒪_X)` is a finite `R`-module
  (`cech_H0_finite`).
* `eq_algebraMap_of_finite_of_embedding`: a finite `R`-algebra with an injective `R`-algebra map
  into `Frac R`, `R` integrally closed, is `R`.
* **`fibre_isPreconnected_of_generic`**: for `X ⊂ ℙᴺ_R` closed and flat over a Noetherian
  integrally closed domain of dimension `≤ 1` (e.g. `𝓞_K`), if `Γ(X, 𝒪_X)` embeds into `K = Frac R`
  over `R` (i.e. `H⁰(X_K, 𝒪) = K`, flatness giving the injectivity), every closed fibre is
  preconnected.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Curves ArithCoh.Geom
  ArithCoh.SheafCoh

namespace ArithCoh.Deligne.Noether

universe u

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤)) (𝔘 : FiniteAffineCover X)

/-- `t ↦ (t|_{Uᵢ})ᵢ` into the actual Čech `0`-cochains of `𝒪_X`. -/
def globalToC0 : ΓR φ ⊤ →ₗ[R] RC0 (baseAction φ (SheafOfModules.unit X.ringCatSheaf)) 𝔘.U :=
  (frameC0R φ (fun i => unitFrame (𝔘.U i))).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => (resAlg φ (le_top : 𝔘.U i ≤ ⊤)).toLinearMap)

theorem globalToC0_mem (t : ΓR φ ⊤) :
    globalToC0 φ 𝔘 t ∈ LinearMap.ker (cechComplexR φ (SheafOfModules.unit X.ringCatSheaf) 𝔘) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  apply (frameC1R φ (fun i => unitFrame (𝔘.U i))).injective
  change frameC1R φ _ (cechD0R _ 𝔘.U (globalToC0 φ 𝔘 t)) = frameC1R φ _ 0
  rw [frameC1R_cechD0R, map_zero, globalToC0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, ← neg_eq_zero, ← cechRingD0_eq_neg_coordD0]
  funext i j
  change resO inf_le_left (resO le_top t) - resO inf_le_right (resO le_top t) = 0
  rw [resO_resO, resO_resO, sub_self]

/-- **`Γ(X, 𝒪_X) → H⁰` of the Čech complex**, injective by the sheaf condition. -/
def globalToCech :
    ΓR φ ⊤ →ₗ[R] LinearMap.ker (cechComplexR φ (SheafOfModules.unit X.ringCatSheaf) 𝔘) :=
  (globalToC0 φ 𝔘).codRestrict _ (globalToC0_mem φ 𝔘)

theorem globalToCech_injective : Function.Injective (globalToCech φ 𝔘) := by
  intro s t hst
  have h : globalToC0 φ 𝔘 s = globalToC0 φ 𝔘 t := congrArg Subtype.val hst
  simp only [globalToC0, LinearMap.comp_apply, LinearEquiv.coe_coe,
    EmbeddingLike.apply_eq_iff_eq] at h
  exact X.sheaf.eq_of_locally_eq' 𝔘.U ⊤ (fun i => homOfLE le_top) 𝔘.covers.ge s t
    (fun i => congrFun h i)

open ArithCoh.Projective in
/-- **`Γ(X, 𝒪_X)` is a finite `R`-module** for `X ⊂ ℙᴺ_R` closed, `R` Noetherian. -/
theorem global_finite {R : Type} [CommRing R] [IsNoetherianRing R] {N : ℕ} {X : Scheme.{0}}
    [X.IsSeparated] (i : X ⟶ space R N) [IsClosedImmersion i] (𝔘 : FiniteAffineCover X) :
    Module.Finite R (ΓR (baseHom (i ≫ structureMap R N)) ⊤) := by
  haveI := cech_H0_finite i (L := SheafOfModules.unit X.ringCatSheaf) (𝔘 := 𝔘)
    (fun j => unitFrame (𝔘.U j))
  exact Module.Finite.of_injective _ (globalToCech_injective _ 𝔘)

/-- A finite `R`-algebra embedded in `Frac R` over `R`, `R` integrally closed, is `R`. -/
theorem eq_algebraMap_of_finite_of_embedding {R K A : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    [Algebra R A] [Module.Finite R A] (ι : A →ₐ[R] K) (hι : Function.Injective ι) (t : A) :
    ∃ a : R, algebraMap R A a = t := by
  have hint : IsIntegral R (ι t) := (Algebra.IsIntegral.isIntegral t).map ι
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨a, hι (by rw [AlgHom.commutes, ha])⟩

theorem algebraMap_ΓR_top (a : R) : algebraMap R (ΓR φ ⊤) a = φ a := by
  change resO le_top (φ a) = φ a
  simp [resO]

open ArithCoh.Projective in
/-- **Connected closed fibres from the generic fibre.** For `X ⊂ ℙᴺ_R` closed and flat over a
Noetherian integrally closed domain `R` of dimension `≤ 1` with fraction field `K`: if `Γ(X, 𝒪_X)`
admits an injective `R`-algebra map to `K`, every fibre over a nonzero prime is preconnected. -/
theorem fibre_isPreconnected_of_generic {R K : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K]
    [IsFractionRing R K] {N : ℕ} {X : Scheme.{0}} [X.IsSeparated] (i : X ⟶ space R N)
    [IsClosedImmersion i] [Flat (i ≫ structureMap R N)] (𝔘 : FiniteAffineCover X)
    (ι : ΓR (baseHom (i ≫ structureMap R N)) ⊤ →ₐ[R] K) (hι : Function.Injective ι)
    (𝔭 : Spec (CommRingCat.of R)) (h𝔭 : 𝔭.asIdeal ≠ ⊥) :
    _root_.IsPreconnected ((i ≫ structureMap R N) ⁻¹' {𝔭}) := by
  haveI := global_finite i 𝔘
  refine fibre_isPreconnected_of_projective i 𝔘 (fun t => ?_) 𝔭 h𝔭
  obtain ⟨a, ha⟩ := eq_algebraMap_of_finite_of_embedding ι hι t
  exact ⟨a, by rw [← algebraMap_ΓR_top]; exact ha⟩

/-- A quasi-compact scheme has a finite affine open cover. -/
theorem exists_finiteAffineCover (X : Scheme.{u}) [CompactSpace X] :
    Nonempty (FiniteAffineCover X) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : X.affineOpens => ((U : X.Opens) : Set X)) (fun U => U.1.isOpen) (by
      intro x _
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset
        (show x ∈ (⊤ : X.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨W, hW⟩, hxW⟩)
  refine ⟨{ ι := t, U := fun U => U.1.1, isAffine := fun U => U.1.2, covers := ?_ }⟩
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩

end ArithCoh.Deligne.Noether
