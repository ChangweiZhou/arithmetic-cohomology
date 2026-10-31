import RequestProject.Deligne.Noether.GenericDegree
import RequestProject.Deligne.Noether.GlobalSections
import RequestProject.Round4E.ProjectiveCurve

/-! # `H⁰(X_K, 𝒪) = K` from geometric irreducibility; connected closed fibres

* `algebraMap_ΓR_injective_of_generic`: a point of `X` over `(0)` makes `R → Γ(X, 𝒪_X)` injective.
* `tensor_frac_injective_isDomain`: for a domain `A ⊇ R`, `K ⊗[R] A` is a localization of `A`
  (a domain, `A ↪ K ⊗[R] A`).
* **`exists_injective_global_toFrac`** (`H⁰(X_K, 𝒪) = K`): `X` integral, `Γ(X, 𝒪_X)` finite over
  `R`, generic fibre geometrically irreducible, `char K = 0` ⇒ an injective `R`-algebra map
  `Γ(X, 𝒪_X) → K`. Proof: `L := K ⊗[R] Γ(X, 𝒪_X)` is a finite field extension of `K`, and
  `X_K → Spec L` (base change of `X → Spec Γ(X, 𝒪_X)`) is surjective, so
  `finrank_eq_one_of_geometricallyIrreducible` gives `L = K`.
* **`fibre_isConnected_of_geometricallyIrreducible`**: `X ⊂ ℙᴺ_R` closed, integral, flat over a
  Noetherian integrally closed domain of dimension `≤ 1` with `char K = 0`, generic fibre
  geometrically irreducible ⇒ every fibre over a nonzero prime is connected (nonempty: `f` is
  proper and dominant).
* `curve_fibre_isConnected`: the same for `C : ProjectiveFlatRelativeCurve K` with `C.X`
  integral; the hypothesis is the consumer's `GeometricallyIrreducible (genericFibreMap C)`
  (definitionally `pullback.snd C.f (Spec.map (algebraMap (𝓞 K) K))`). Geometric integrality
  implies it (Mathlib instance).
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace ArithCoh.Deligne.Noether

section Generic
open ArithCoh.Geom ArithCoh.Curves

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- `R → Γ(X, 𝒪_X)` is injective when some point of `X` lies over the generic point. -/
theorem algebraMap_ΓR_injective_of_generic
    (hgen : ∃ x : X, (f x).asIdeal = ⊥) :
    Function.Injective (algebraMap R (ΓR (baseHom f) ⊤)) := by
  obtain ⟨x, hx⟩ := hgen
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hfx := congrArg (fun φ : X ⟶ Spec (CommRingCat.of R) => (φ x).asIdeal) (eq_toSpecΓ_comp f)
  simp only [Scheme.Hom.comp_apply, Spec.map_apply, hx] at hfx
  have hmem : a ∈ ((⊥ : Ideal R)) := by
    rw [hfx, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    have : ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom a = 0 := by
      rw [algebraMap_ΓR_top] at ha
      exact ha
    rw [this]
    exact Ideal.zero_mem _
  exact (Submodule.mem_bot R).mp hmem

/-- `K ⊗[R] A` is a localization of a domain `A ⊇ R`: a domain, and `A → K ⊗[R] A` is injective. -/
theorem tensor_frac_injective_isDomain {A : Type u} [CommRing A] [IsDomain A] [Algebra R A]
    (hA : Function.Injective (algebraMap R A)) :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[R] K ⊗[R] A) ∧
      IsDomain (K ⊗[R] A) := by
  letI : Algebra A (K ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  have hM : Algebra.algebraMapSubmonoid A (nonZeroDivisors R) ≤ nonZeroDivisors A := by
    apply le_nonZeroDivisors_of_noZeroDivisors
    rintro ⟨r, hr, h0⟩
    exact nonZeroDivisors.ne_zero hr (hA (by rw [h0, map_zero]))
  haveI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) (K ⊗[R] A) :=
    inferInstance
  exact ⟨IsLocalization.injective (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors R))
    (S := K ⊗[R] A) hM, IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)) (S := K ⊗[R] A) hM⟩

/-- **`H⁰(X_K, 𝒪) = K`.** `X` integral over a domain `R` with `Γ(X, 𝒪_X)` finite over `R` and
geometrically irreducible generic fibre (`K = Frac R` of characteristic `0`): `Γ(X, 𝒪_X)` embeds
into `K` over `R`. -/
theorem exists_injective_global_toFrac [CharZero K] [IsIntegral X]
    [GeometricallyIrreducible (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    [Module.Finite R (ΓR (baseHom f) ⊤)] :
    ∃ ι : ΓR (baseHom f) ⊤ →ₐ[R] K, Function.Injective ι := by
  set g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K)) with hg_def
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨z, hz⟩ := (pullback.snd f g).surjective p
  have hgen : ∃ x : X, (f x).asIdeal = ⊥ := by
    refine ⟨pullback.fst f g z, ?_⟩
    have hc := congrArg (fun φ : pullback f g ⟶ Spec (CommRingCat.of R) => φ z)
      (pullback.condition (f := f) (g := g))
    simp only [Scheme.Hom.comp_apply] at hc
    rw [hc, hz, hg_def, Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal,
      CommRingCat.hom_ofHom]
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)
  have hinjA := algebraMap_ΓR_injective_of_generic f hgen
  haveI : IsDomain (ΓR (baseHom f) ⊤) := inferInstanceAs (IsDomain Γ(X, ⊤))
  obtain ⟨hR, hD⟩ := tensor_frac_injective_isDomain (K := K) hinjA
  haveI : IsArtinianRing (K ⊗[R] ΓR (baseHom f) ⊤) := IsArtinianRing.of_finite K _
  have hT : IsField (K ⊗[R] ΓR (baseHom f) ⊤) := IsArtinianRing.isField_of_isDomain _
  have hψ : f = X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (ΓR (baseHom f) ⊤))) := by
    conv_lhs => rw [eq_toSpecΓ_comp f]
    congr 2
    ext a
    exact (algebraMap_ΓR_top _ a).symm
  let h : pullback f g ⟶ Spec (CommRingCat.of (K ⊗[R] ΓR (baseHom f) ⊤)) :=
    pullback.map f g (Spec.map (CommRingCat.ofHom (algebraMap R (ΓR (baseHom f) ⊤)))) g X.toSpecΓ
      (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hψ) (by simp) ≫
      (pullbackSymmetry _ _).hom ≫ (pullbackSpecIso R K (ΓR (baseHom f) ⊤)).hom
  have hg : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (K ⊗[R] ΓR (baseHom f) ⊤))) =
      pullback.snd f g := by
    simp only [h, Category.assoc, pullbackSpecIso_hom_fst']
    erw [pullbackSymmetry_hom_comp_fst]
    simp
  letI : Field (K ⊗[R] ΓR (baseHom f) ⊤) := hT.toField
  haveI : Surjective h := ⟨fun y => ⟨z, Subsingleton.elim _ _⟩⟩
  have h1 : Module.finrank K (K ⊗[R] ΓR (baseHom f) ⊤) = 1 :=
    finrank_eq_one_of_geometricallyIrreducible (pullback.snd f g) h hg
  have hbij : Function.Bijective (algebraMap K (K ⊗[R] ΓR (baseHom f) ⊤)) := by
    refine ⟨(algebraMap K (K ⊗[R] ΓR (baseHom f) ⊤)).injective, fun t => ?_⟩
    have htop := (Subalgebra.bot_eq_top_iff_finrank_eq_one (F := K)
      (E := K ⊗[R] ΓR (baseHom f) ⊤)).mpr h1
    have ht : t ∈ (⊥ : Subalgebra K (K ⊗[R] ΓR (baseHom f) ⊤)) := htop ▸ Algebra.mem_top
    exact Algebra.mem_bot.mp ht
  let e : K ≃ₐ[R] K ⊗[R] ΓR (baseHom f) ⊤ :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R K (K ⊗[R] ΓR (baseHom f) ⊤)) hbij
  refine ⟨(e.symm : K ⊗[R] ΓR (baseHom f) ⊤ →ₐ[R] K).comp Algebra.TensorProduct.includeRight, ?_⟩
  exact e.symm.injective.comp hR

end Generic

section Projective
open ArithCoh.Geom ArithCoh.Curves ArithCoh.Projective

/-- A geometrically irreducible generic fibre is nonempty: some point lies over `(0)`. -/
theorem exists_mem_generic_of_geometricallyIrreducible {R K : Type u} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsDomain R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R))
    [GeometricallyIrreducible (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))] :
    ∃ x : X, (f x).asIdeal = ⊥ := by
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨z, hz⟩ := (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K)))).surjective p
  refine ⟨pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R K))) z, ?_⟩
  have hc := congrArg (fun φ => φ z)
    (pullback.condition (f := f) (g := Spec.map (CommRingCat.ofHom (algebraMap R K))))
  simp only [Scheme.Hom.comp_apply] at hc
  rw [hc, hz, Spec.map_apply, PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal,
    CommRingCat.hom_ofHom]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R K)

/-- **Connected closed fibres.** `X ⊂ ℙᴺ_R` closed, integral, flat over a Noetherian integrally
closed domain `R` of dimension `≤ 1` whose fraction field `K` has characteristic `0`, with
geometrically irreducible generic fibre: every fibre over a nonzero prime is connected. -/
theorem fibre_isConnected_of_geometricallyIrreducible {R K : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CharZero K] {N : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (i : X ⟶ space R N) [IsClosedImmersion i] (f : X ⟶ Spec (CommRingCat.of R))
    (hf : i ≫ structureMap R N = f) [Flat f]
    [GeometricallyIrreducible (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    (𝔭 : Spec (CommRingCat.of R)) (h𝔭 : 𝔭.asIdeal ≠ ⊥) :
    _root_.IsConnected (f ⁻¹' {𝔭}) := by
  subst hf
  haveI := structureMap_isProper R N
  haveI : X.IsSeparated :=
    ⟨by rw [← terminal.comp_from (i ≫ structureMap R N)]; infer_instance⟩
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (i ≫ structureMap R N)
  obtain ⟨𝔘⟩ := exists_finiteAffineCover X
  haveI := global_finite i 𝔘
  obtain ⟨ι, hι⟩ := exists_injective_global_toFrac (K := K) (i ≫ structureMap R N)
  refine ⟨?_, fibre_isPreconnected_of_generic i 𝔘 ι hι 𝔭 h𝔭⟩
  obtain ⟨x, hx⟩ := exists_mem_generic_of_geometricallyIrreducible (K := K) (i ≫ structureMap R N)
  have hcl : IsClosed (Set.range (i ≫ structureMap R N)) :=
    (i ≫ structureMap R N).isClosedMap.isClosed_range
  have hle : ((i ≫ structureMap R N) x).asIdeal ≤ 𝔭.asIdeal := hx ▸ bot_le
  have hmem : 𝔭 ∈ Set.range (i ≫ structureMap R N) :=
    hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
      ((PrimeSpectrum.le_iff_mem_closure (R := R) _ _).mp hle)
  obtain ⟨y, hy⟩ := hmem
  exact ⟨y, hy⟩

open NumberField in
/-- The same for a projective flat relative curve over `𝓞_K` (integral total space, geometrically
irreducible generic fibre). -/
theorem curve_fibre_isConnected {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    [GeometricallyIrreducible
      (pullback.snd C.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))))]
    (𝔭 : Spec (CommRingCat.of (𝓞 K))) (h𝔭 : 𝔭.asIdeal ≠ ⊥) :
    _root_.IsConnected (C.f ⁻¹' {𝔭}) := by
  haveI := C.closed
  haveI := C.flat
  haveI : Ring.KrullDimLE 1 (𝓞 K) :=
    Ring.krullDimLE_one_iff_of_isPrime_bot.mpr fun I hI hp => Ideal.IsPrime.isMaximal hp hI
  exact fibre_isConnected_of_geometricallyIrreducible (K := K) C.embedding C.f C.overBase 𝔭 h𝔭

end Projective

end ArithCoh.Deligne.Noether
