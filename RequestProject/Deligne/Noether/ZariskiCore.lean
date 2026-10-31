import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.OrderIsoNat

/-! # Zariski connectedness of fibres: the algebraic core (route (a), no completions)

* `exists_artinRees_twoTerm`: for `d : M₀ → M₁` with `M₁/d(M₀)` Noetherian there is `c` with
  `d s = π^{m+c} t ⇒ s ∈ ker d + π^m M₀` (the `H¹`-torsion `ker π^n` stabilizes).
* `cechRingD0`: the Čech differential `C⁰ → C¹` of a cover with section rings `B i`, overlaps `Bp i j`.
* `isClopen_preimage_quot`: a closed `S ⊆ V(π)` with closed complement in `V(π)` is clopen in
  `Spec(B/π^m)`.
* **`cech_fibre_not_split`**: if `H⁰ = ker d = R` and `H¹ = Z/d(C⁰)` is Noetherian (`Z` the
  cocycles, `π`-saturated), then `V(π)` has no decomposition into two closed pieces, compatible on
  overlaps, with points of both pieces over one prime `𝔭 ∋ π` of `R`. Proof: the clopen pieces give
  idempotents `εᵢ ∈ Bᵢ/π^{1+c}` agreeing on overlaps (uniqueness of the idempotent of a clopen);
  their lifts `e` have `d e ∈ π^{1+c} Z`, so by Artin–Rees `e ≡ a mod π` for one `a ∈ R`; then
  `a ∉ 𝔭` (at the point of `S`) and `a ∈ 𝔭` (at the point of the complement).

Applied to the Čech complex of `O_X` on a finite affine cover of a proper flat `X/O_K`, with
`H⁰(X,O_X) = O_K` and `H¹(X,O_X)` finite, this gives connectedness of every closed fibre `X_v`
(take `π ∈ 𝔭_v`; other fibres in `V(π)` go to the complement). The scheme-level application is
recorded as open in docs/FALTINGS_NOETHER_MODULI_ROWS.md.
-/

set_option autoImplicit false

namespace ArithCoh.Deligne.Noether

/-- **Artin–Rees for a two-term complex with Noetherian `H¹`** (the degree-0 theorem on formal
functions). If `M₁ / d(M₀)` is Noetherian, there is `c` with: `d s = π^{m+c} t` implies
`s ∈ ker d + π^m M₀`. -/
theorem exists_artinRees_twoTerm {R M₀ M₁ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀]
    [AddCommGroup M₁] [Module R M₁] (d : M₀ →ₗ[R] M₁) (π : R)
    [IsNoetherian R (M₁ ⧸ LinearMap.range d)] :
    ∃ c : ℕ, ∀ (m : ℕ) (s : M₀) (t : M₁), d s = π ^ (m + c) • t →
      ∃ q : M₀, d (s - π ^ m • q) = 0 := by
  let H := M₁ ⧸ LinearMap.range d
  let K : ℕ →o Submodule R H :=
    ⟨fun n => LinearMap.ker ((π ^ n) • LinearMap.id : H →ₗ[R] H), fun a b hab z hz => by
      simp only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_coe, id_eq] at hz ⊢
      rw [← Nat.add_sub_cancel' hab, pow_add, mul_comm, mul_smul, hz, smul_zero]⟩
  obtain ⟨c, hc⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) K
  refine ⟨c, fun m s t hst => ?_⟩
  have ht : (Submodule.Quotient.mk t : H) ∈ K (m + c) := by
    simp only [K, OrderHom.coe_mk, LinearMap.mem_ker, LinearMap.smul_apply]
    rw [LinearMap.id_apply, ← Submodule.Quotient.mk_smul, ← hst, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self d s
  rw [← hc (m + c) (by omega)] at ht
  simp only [K, OrderHom.coe_mk, LinearMap.mem_ker, LinearMap.smul_apply] at ht
  rw [LinearMap.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ht
  obtain ⟨q, hq⟩ := ht
  refine ⟨q, ?_⟩
  rw [map_sub, map_smul, hq, hst, ← mul_smul, ← pow_add, add_comm, sub_self]

open PrimeSpectrum

section Cech

variable {R : Type*} [CommRing R] {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra R (B i)] {Bp : ι → ι → Type*} [∀ i j, CommRing (Bp i j)] [∀ i j, Algebra R (Bp i j)]
  (ρl : ∀ i j, B i →ₐ[R] Bp i j) (ρr : ∀ i j, B j →ₐ[R] Bp i j)

/-- The Čech differential `C⁰ → C¹` of a cover with section rings `B i` and overlap rings `Bp i j`:
`(d s)ᵢⱼ = s_i|_{ij} − s_j|_{ij}`. -/
def cechRingD0 : (∀ i, B i) →ₗ[R] (∀ i j, Bp i j) where
  toFun s i j := ρl i j (s i) - ρr i j (s j)
  map_add' s s' := by funext i j; simp only [Pi.add_apply, map_add]; abel
  map_smul' r s := by funext i j; simp [smul_sub]

theorem cechRingD0_apply (s : ∀ i, B i) (i j : ι) : cechRingD0 ρl ρr s i j = ρl i j (s i) - ρr i j (s j) :=
  rfl

/-- A closed `S ⊆ V(π)` whose complement in `V(π)` is closed pulls back to a clopen subset of
`Spec(B/(π^m))`. -/
theorem isClopen_preimage_quot {B : Type*} [CommRing B] (π : B) (m : ℕ) (S : Set (PrimeSpectrum B))
    (hcl : IsClosed S) (hcl' : IsClosed (zeroLocus {π} \ S)) :
    IsClopen (comap (Ideal.Quotient.mk (Ideal.span {π ^ m})) ⁻¹' S) := by
  let q := Ideal.Quotient.mk (Ideal.span {π ^ m})
  have hz : ∀ z : PrimeSpectrum (B ⧸ Ideal.span {π ^ m}), comap q z ∈ zeroLocus {π} := by
    intro z
    rw [mem_zeroLocus, Set.singleton_subset_iff]
    have h0 : q (π ^ m) ∈ z.asIdeal := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]; exact z.asIdeal.zero_mem
    have : π ^ m ∈ (comap q z).asIdeal := h0
    exact (comap q z).isPrime.mem_of_pow_mem m this
  have : (comap q ⁻¹' S)ᶜ = comap q ⁻¹' (zeroLocus {π} \ S) := by
    ext z; simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_diff, hz z, true_and]
  refine ⟨hcl.preimage (continuous_comap q), ?_⟩
  rw [← isClosed_compl_iff, this]
  exact hcl'.preimage (continuous_comap q)

/-- **Zariski connectedness, algebraic core (via Artin–Rees, no completions).** Data of an affine
cover: section rings `B i`, overlap rings `Bp i j`, restrictions `ρl, ρr`, cocycles `Z ⊇ d(C⁰)`
saturated for `π` (torsion-free `C²`), Noetherian `H¹ = Z/d(C⁰)`, and `H⁰ = ker d = R`.
Then the fibre `V(π)` admits no decomposition into two closed pieces `S`, `V(π) ∖ S`, compatible
on overlaps, with a point of `S` and a point of `V(π) ∖ S` over the same prime `𝔭` of `R`. -/
theorem cech_fibre_not_split (π : R) (Z : Submodule R (∀ i j, Bp i j))
    (hdZ : ∀ s, cechRingD0 ρl ρr s ∈ Z) (hsat : ∀ (k : ℕ) t, π ^ k • t ∈ Z → t ∈ Z)
    [IsNoetherian R (Z ⧸ LinearMap.range ((cechRingD0 ρl ρr).codRestrict Z hdZ))]
    (H0 : ∀ s, cechRingD0 ρl ρr s = 0 → ∃ a : R, ∀ i, s i = algebraMap R (B i) a)
    (S : ∀ i, Set (PrimeSpectrum (B i))) (hS : ∀ i, S i ⊆ zeroLocus {algebraMap R (B i) π})
    (hScl : ∀ i, IsClosed (S i)) (hScl' : ∀ i, IsClosed (zeroLocus {algebraMap R (B i) π} \ S i))
    (hcomp : ∀ i j, comap (ρl i j : B i →+* Bp i j) ⁻¹' S i = comap (ρr i j : B j →+* Bp i j) ⁻¹' S j)
    (𝔭 : Ideal R) (i j : ι) (x : PrimeSpectrum (B i)) (hx : x ∈ S i)
    (hx𝔭 : x.asIdeal.comap (algebraMap R (B i)) = 𝔭)
    (y : PrimeSpectrum (B j)) (hy : y ∈ zeroLocus {algebraMap R (B j) π} \ S j)
    (hy𝔭 : y.asIdeal.comap (algebraMap R (B j)) = 𝔭) : False := by
  classical
  obtain ⟨c, hc⟩ := exists_artinRees_twoTerm ((cechRingD0 ρl ρr).codRestrict Z hdZ) π
  set m := 1 + c with hm
  let I : ∀ k, Ideal (B k) := fun k => Ideal.span {algebraMap R (B k) π ^ m}
  let Ip : ∀ k l, Ideal (Bp k l) := fun k l => Ideal.span {algebraMap R (Bp k l) π ^ m}
  let q : ∀ k, B k →+* B k ⧸ I k := fun k => Ideal.Quotient.mk (I k)
  let qp : ∀ k l, Bp k l →+* Bp k l ⧸ Ip k l := fun k l => Ideal.Quotient.mk (Ip k l)
  -- idempotents
  have hclo : ∀ k, IsClopen (comap (q k) ⁻¹' S k) := fun k =>
    isClopen_preimage_quot _ m _ (hScl k) (hScl' k)
  choose ε hε hεS using fun k => (PrimeSpectrum.isClopen_iff.mp (hclo k))
  choose e he using fun k => Ideal.Quotient.mk_surjective (ε k)
  -- the induced maps on quotients
  have hIl : ∀ k l, I k ≤ (Ip k l).comap (ρl k l : B k →+* Bp k l) := fun k l => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      RingHom.coe_coe, AlgHom.commutes]; exact Ideal.mem_span_singleton_self _
  have hIr : ∀ k l, I l ≤ (Ip k l).comap (ρr k l : B l →+* Bp k l) := fun k l => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_pow,
      RingHom.coe_coe, AlgHom.commutes]; exact Ideal.mem_span_singleton_self _
  let φl : ∀ k l, B k ⧸ I k →+* Bp k l ⧸ Ip k l := fun k l => Ideal.quotientMap _ _ (hIl k l)
  let φr : ∀ k l, B l ⧸ I l →+* Bp k l ⧸ Ip k l := fun k l => Ideal.quotientMap _ _ (hIr k l)
  have hφl : ∀ k l, (φl k l).comp (q k) = (qp k l).comp (ρl k l : B k →+* Bp k l) := fun k l => by
    ext z; rfl
  have hφr : ∀ k l, (φr k l).comp (q l) = (qp k l).comp (ρr k l : B l →+* Bp k l) := fun k l => by
    ext z; rfl
  have hbo : ∀ (k l n : ι) (ψ : B n ⧸ I n →+* Bp k l ⧸ Ip k l) (ρ : B n →+* Bp k l),
      ψ.comp (q n) = (qp k l).comp ρ →
      (basicOpen (ψ (ε n)) : Set (PrimeSpectrum (Bp k l ⧸ Ip k l))) =
        comap (qp k l) ⁻¹' (comap ρ ⁻¹' S n) := by
    intro k l n ψ ρ hψ
    have h1 : (basicOpen (ψ (ε n)) : Set (PrimeSpectrum (Bp k l ⧸ Ip k l))) =
        comap ψ ⁻¹' (basicOpen (ε n) : Set (PrimeSpectrum (B n ⧸ I n))) := by
      rw [← comap_basicOpen]; rfl
    rw [h1, ← hεS n]
    ext z
    simp only [Set.mem_preimage]
    have : comap (q n) (comap ψ z) = comap ρ (comap (qp k l) z) := by
      ext1; simp only [comap_asIdeal, Ideal.comap_comap, hψ]
    rw [this]
  have heq : ∀ k l, φl k l (ε k) = φr k l (ε l) := by
    intro k l
    apply basicOpen_injOn_isIdempotentElem ((hε k).map (φl k l)) ((hε l).map (φr k l))
    apply SetLike.ext'
    rw [hbo k l k (φl k l) _ (hφl k l), hbo k l l (φr k l) _ (hφr k l), hcomp k l]
  have hmem : ∀ k l, cechRingD0 ρl ρr e k l ∈ Ip k l := by
    intro k l
    rw [cechRingD0_apply, ← Ideal.Quotient.eq_zero_iff_mem, map_sub]
    have hl : qp k l (ρl k l (e k)) = φl k l (Ideal.Quotient.mk (I k) (e k)) :=
      (RingHom.congr_fun (hφl k l) (e k)).symm
    have hr : qp k l (ρr k l (e l)) = φr k l (Ideal.Quotient.mk (I l) (e l)) :=
      (RingHom.congr_fun (hφr k l) (e l)).symm
    change qp k l (ρl k l (e k)) - qp k l (ρr k l (e l)) = 0
    rw [hl, hr, he k, he l, heq k l, sub_self]
  choose t ht using fun k l => Ideal.mem_span_singleton'.mp (hmem k l)
  have hdt : cechRingD0 ρl ρr e = π ^ m • t := by
    funext k l
    rw [← ht k l, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, map_pow, mul_comm]
  have htZ : t ∈ Z := hsat m t (hdt ▸ hdZ e)
  obtain ⟨q0, hq0⟩ := hc 1 e ⟨t, htZ⟩ (by
    apply Subtype.ext
    simp only [LinearMap.codRestrict_apply, SetLike.val_smul]
    rw [hdt, hm])
  have hq0' : cechRingD0 ρl ρr (e - π ^ 1 • q0) = 0 := congrArg Subtype.val hq0
  obtain ⟨a, ha⟩ := H0 _ hq0'
  have hval : ∀ (k : ι) (P : PrimeSpectrum (B k)), P ∈ zeroLocus {algebraMap R (B k) π} →
      (algebraMap R (B k) a ∈ P.asIdeal ↔ e k ∈ P.asIdeal) := by
    intro k P hP
    have hπP : algebraMap R (B k) π ∈ P.asIdeal := by
      rw [mem_zeroLocus, Set.singleton_subset_iff] at hP; exact hP
    have hk := ha k
    simp only [Pi.sub_apply, pow_one, Algebra.smul_def] at hk
    rw [← hk]
    have : algebraMap R (B k) π * q0 k ∈ P.asIdeal := P.asIdeal.mul_mem_right _ hπP
    constructor
    · intro h; have := P.asIdeal.add_mem h this; simpa using this
    · intro h; exact P.asIdeal.sub_mem h this
  have hlift : ∀ (k : ι) (P : PrimeSpectrum (B k)), P ∈ zeroLocus {algebraMap R (B k) π} →
      ∃ P' : PrimeSpectrum (B k ⧸ I k), comap (q k) P' = P := by
    intro k P hP
    have hr := range_comap_of_surjective (B k ⧸ I k) (q k) Ideal.Quotient.mk_surjective
    have : P ∈ zeroLocus (RingHom.ker (q k) : Set (B k)) := by
      rw [Ideal.mk_ker, mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_le,
        Set.singleton_subset_iff, SetLike.mem_coe]
      rw [mem_zeroLocus, Set.singleton_subset_iff] at hP
      exact P.asIdeal.pow_mem_of_mem hP m (by omega)
    rw [← hr] at this
    exact this
  have hev : ∀ (k : ι) (P' : PrimeSpectrum (B k ⧸ I k)),
      (e k ∈ (comap (q k) P').asIdeal ↔ P' ∉ comap (q k) ⁻¹' S k) := by
    intro k P'
    rw [hεS k, SetLike.mem_coe, mem_basicOpen, not_not, comap_asIdeal, Ideal.mem_comap]
    change Ideal.Quotient.mk _ (e k) ∈ _ ↔ _
    rw [he k]
  obtain ⟨x', rfl⟩ := hlift i x (hS i hx)
  obtain ⟨y', rfl⟩ := hlift j y hy.1
  have hxa : a ∉ 𝔭 := by
    rw [← hx𝔭, Ideal.mem_comap, hval i _ (hS i hx), hev i x', not_not]; exact hx
  have hya : a ∈ 𝔭 := by
    rw [← hy𝔭, Ideal.mem_comap, hval j _ hy.1, hev j y']; exact hy.2
  exact hxa hya


end Cech

