import RequestProject.Deligne.Noether.CechCoverH1

/-! # Zariski connectedness of the closed fibres (assembly of G1–G5)

* `isClosed_zeroLocus_diff_singleton`: in a Noetherian domain of dimension `≤ 1`, `V(π) ∖ {𝔭}`
  is closed for `π ≠ 0` (`R/(π)` is Artinian, so `V(π)` is discrete).
* **`fibre_isPreconnected_of_cech`**: let `X` be separated and flat over such a domain `R`, with a
  finite affine cover `𝔘` whose `H¹(𝒪_X)` (coordinate cocycles mod coboundaries) is a Noetherian
  `R`-module, and with every global section of `𝒪_X` coming from `R`. Then every closed fibre
  `f⁻¹(𝔭)`, `𝔭 ≠ 0`, is preconnected.
* **`fibre_isPreconnected_of_projective`**: the same for `X ⊂ ℙᴺ_R` closed and flat, where the
  Noetherian `H¹` is `cechO1Z_quot_noetherian`. The only remaining input is `Γ(X, 𝒪_X) = R`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Curves ArithCoh.Geom

namespace ArithCoh.Deligne.Noether

/-- In a Noetherian domain of dimension `≤ 1`, `V(π) ∖ {𝔭}` is closed for `π ≠ 0`. -/
theorem isClosed_zeroLocus_diff_singleton {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] {π : R} (hπ : π ≠ 0) (p : PrimeSpectrum R) :
    IsClosed (PrimeSpectrum.zeroLocus {π} \ {p}) := by
  have hfl := isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero hπ)
  rw [isFiniteLength_iff_isNoetherian_isArtinian] at hfl
  haveI : IsArtinian R (R ⧸ Ideal.span {π}) := hfl.2
  haveI : IsArtinianRing (R ⧸ Ideal.span {π}) := isArtinian_of_tower R inferInstance
  let q : R →+* R ⧸ Ideal.span {π} := Ideal.Quotient.mk _
  have hE := PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective
  have hr : Set.range (PrimeSpectrum.comap q) = PrimeSpectrum.zeroLocus {π} := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span]
  rw [← Set.image_preimage_eq_of_subset (hr ▸ Set.diff_subset :
    PrimeSpectrum.zeroLocus {π} \ {p} ⊆ Set.range (PrimeSpectrum.comap q))]
  exact hE.isClosedMap _ (isClosed_discrete _)

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  {X : Scheme.{u}} [X.IsSeparated] (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]

theorem fromSpec_mem_preimage_zeroLocus_iff {U : X.Opens} (hU : IsAffineOpen U) (π : R)
    (P : PrimeSpectrum (ΓR (baseHom f) U)) :
    hU.fromSpec P ∈ f ⁻¹' PrimeSpectrum.zeroLocus {π} ↔
      P ∈ PrimeSpectrum.zeroLocus {algebraMap R (ΓR (baseHom f) U) π} := by
  rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, PrimeSpectrum.mem_zeroLocus,
    Set.singleton_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, SetLike.mem_coe,
    fromSpec_over f hU P, Ideal.mem_comap]
  rfl

/-- **Zariski connectedness of the closed fibres** (route (a), via `cech_fibre_not_split`). -/
theorem fibre_isPreconnected_of_cech (𝔘 : FiniteAffineCover X)
    [IsNoetherian R (cechO1Z (baseHom f) 𝔘.U ⧸ LinearMap.range (cechO1DL (baseHom f) 𝔘.U))]
    (hΓ : ∀ t : Γ(X, ⊤), ∃ a : R, baseHom f a = t)
    (𝔭 : Spec (CommRingCat.of R)) (h𝔭 : 𝔭.asIdeal ≠ ⊥) : _root_.IsPreconnected (f ⁻¹' {𝔭}) := by
  classical
  have hmax : 𝔭.asIdeal.IsMaximal :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ h𝔭 inferInstance
  have hFcl : IsClosed (f ⁻¹' {𝔭}) :=
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔭).2 hmax).preimage f.continuous
  rw [_root_.isPreconnected_iff_subset_of_fully_disjoint_closed hFcl]
  intro u v hu hv huv hdis
  by_contra hne
  rw [not_or] at hne
  obtain ⟨y, hyF, hyu⟩ := Set.not_subset.mp hne.1
  obtain ⟨x, hxF, hxv⟩ := Set.not_subset.mp hne.2
  have hxu : x ∈ u := (huv hxF).resolve_right hxv
  obtain ⟨π, hπ𝔭, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔭
  let T : Set X := f ⁻¹' PrimeSpectrum.zeroLocus {π}
  let Sx : Set X := f ⁻¹' {𝔭} ∩ u
  have hFT : f ⁻¹' {𝔭} ⊆ T := fun z hz => by
    have hz' : f z = 𝔭 := hz
    change f z ∈ PrimeSpectrum.zeroLocus {π}
    rw [hz', PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact hπ𝔭
  have hTS : T \ Sx = (f ⁻¹' {𝔭} ∩ v) ∪ f ⁻¹' (PrimeSpectrum.zeroLocus {π} \ {𝔭}) := by
    ext z
    simp only [T, Sx, Set.mem_diff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hzS⟩
      by_cases hz𝔭 : f z = 𝔭
      · exact Or.inl ⟨hz𝔭, (huv (show z ∈ f ⁻¹' {𝔭} from hz𝔭)).resolve_left
        (fun h => hzS ⟨hz𝔭, h⟩)⟩
      · exact Or.inr ⟨hz, hz𝔭⟩
    · rintro (⟨hz𝔭, hzv⟩ | ⟨hz, hz𝔭⟩)
      · exact ⟨hFT hz𝔭, fun h => Set.disjoint_left.mp hdis h.2 hzv⟩
      · exact ⟨hz, fun h => hz𝔭 h.1⟩
  have hTScl : IsClosed (T \ Sx) := by
    rw [hTS]
    exact (hFcl.inter hv).union
      ((isClosed_zeroLocus_diff_singleton hπ0 𝔭).preimage f.continuous)
  let S : ∀ k : 𝔘.ι, Set (PrimeSpectrum (ΓR (baseHom f) (𝔘.U k))) :=
    fun k => {P | (𝔘.isAffine k).fromSpec P ∈ Sx}
  have hmemT := fun k => fromSpec_mem_preimage_zeroLocus_iff f (𝔘.isAffine k) π
  have hpt : ∀ z : X, ∃ (k : 𝔘.ι) (P : PrimeSpectrum (ΓR (baseHom f) (𝔘.U k))),
      (𝔘.isAffine k).fromSpec P = z := by
    intro z
    have hz : z ∈ iSup 𝔘.U := by rw [𝔘.covers]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    have hk' : z ∈ Set.range (𝔘.isAffine k).fromSpec := by
      rw [(𝔘.isAffine k).range_fromSpec]; exact hk
    obtain ⟨P, hP⟩ := hk'
    exact ⟨k, P, hP⟩
  obtain ⟨kx, Px, hPx⟩ := hpt x
  obtain ⟨ky, Py, hPy⟩ := hpt y
  have hS : ∀ k, S k ⊆ PrimeSpectrum.zeroLocus {algebraMap R (ΓR (baseHom f) (𝔘.U k)) π} :=
    fun k P hP => (hmemT k P).mp (hFT hP.1)
  have hScl : ∀ k, IsClosed (S k) := fun k =>
    (hFcl.inter hu).preimage (𝔘.isAffine k).fromSpec.continuous
  have hScl' : ∀ k,
      IsClosed (PrimeSpectrum.zeroLocus {algebraMap R (ΓR (baseHom f) (𝔘.U k)) π} \ S k) := by
    intro k
    have e : PrimeSpectrum.zeroLocus {algebraMap R (ΓR (baseHom f) (𝔘.U k)) π} \ S k =
        (𝔘.isAffine k).fromSpec ⁻¹' (T \ Sx) := by
      ext P
      simp only [Set.mem_diff, Set.mem_preimage, S, Set.mem_setOf_eq]
      rw [← hmemT k P]
    rw [e]
    exact hTScl.preimage (𝔘.isAffine k).fromSpec.continuous
  have hcomp : ∀ k l, PrimeSpectrum.comap
      (coverRestrL (baseHom f) 𝔘.U k l :
        ΓR (baseHom f) (𝔘.U k) →+* ΓR (baseHom f) (𝔘.U k ⊓ 𝔘.U l)) ⁻¹' S k =
      PrimeSpectrum.comap
      (coverRestrR (baseHom f) 𝔘.U k l :
        ΓR (baseHom f) (𝔘.U l) →+* ΓR (baseHom f) (𝔘.U k ⊓ 𝔘.U l)) ⁻¹' S l := by
    intro k l
    ext Q
    change (𝔘.isAffine k).fromSpec (PrimeSpectrum.comap (resO inf_le_left) Q) ∈ Sx ↔
      (𝔘.isAffine l).fromSpec (PrimeSpectrum.comap (resO inf_le_right) Q) ∈ Sx
    rw [comap_res_fromSpec _ (𝔘.isAffine_inf k l), comap_res_fromSpec _ (𝔘.isAffine_inf k l)]
  have hxS : Px ∈ S kx := by
    change (𝔘.isAffine kx).fromSpec Px ∈ Sx
    rw [hPx]; exact ⟨hxF, hxu⟩
  have hx𝔭 : Px.asIdeal.comap (algebraMap R (ΓR (baseHom f) (𝔘.U kx))) = 𝔭.asIdeal := by
    have e := fromSpec_over f (𝔘.isAffine kx) Px
    rw [hPx, show f x = 𝔭 from hxF] at e
    exact e.symm
  have hyS : Py ∈ PrimeSpectrum.zeroLocus {algebraMap R (ΓR (baseHom f) (𝔘.U ky)) π} \ S ky := by
    refine ⟨(hmemT ky Py).mp (by rw [hPy]; exact hFT hyF), fun h => hyu ?_⟩
    have h' : (𝔘.isAffine ky).fromSpec Py ∈ Sx := h
    rw [hPy] at h'
    exact h'.2
  have hy𝔭 : Py.asIdeal.comap (algebraMap R (ΓR (baseHom f) (𝔘.U ky))) = 𝔭.asIdeal := by
    have e := fromSpec_over f (𝔘.isAffine ky) Py
    rw [hPy, show f y = 𝔭 from hyF] at e
    exact e.symm
  exact cech_fibre_not_split (coverRestrL (baseHom f) 𝔘.U) (coverRestrR (baseHom f) 𝔘.U) π
    (cechO1Z (baseHom f) 𝔘.U) (cechRingD0_mem (baseHom f) 𝔘.U)
    (cechO1Z_saturated_of_flat f 𝔘 hπ0)
    (cech_H0_of_global (baseHom f) 𝔘.U 𝔘.covers hΓ) S hS hScl hScl' hcomp 𝔭.asIdeal kx ky
    Px hxS hx𝔭 Py hyS hy𝔭

open ArithCoh.Projective in
/-- **Connected closed fibres of a projective flat model**, given `Γ(X, 𝒪_X) = R`: for
`X ⊂ ℙᴺ_R` closed and flat over a Noetherian domain of dimension `≤ 1`, every fibre over a
nonzero prime is preconnected. -/
theorem fibre_isPreconnected_of_projective {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] {N : ℕ} {X : Scheme.{0}} [X.IsSeparated]
    (i : X ⟶ space R N) [IsClosedImmersion i] [Flat (i ≫ structureMap R N)]
    (𝔘 : FiniteAffineCover X) (hΓ : ∀ t : Γ(X, ⊤), ∃ a : R, baseHom (i ≫ structureMap R N) a = t)
    (𝔭 : Spec (CommRingCat.of R)) (h𝔭 : 𝔭.asIdeal ≠ ⊥) :
    _root_.IsPreconnected ((i ≫ structureMap R N) ⁻¹' {𝔭}) := by
  haveI := cechO1Z_quot_noetherian i 𝔘
  exact fibre_isPreconnected_of_cech (i ≫ structureMap R N) 𝔘 hΓ 𝔭 h𝔭

end ArithCoh.Deligne.Noether
