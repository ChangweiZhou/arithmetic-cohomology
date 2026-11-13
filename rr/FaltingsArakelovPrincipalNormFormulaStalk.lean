import FaltingsArakelovPrincipalNormFormulaAlgebra
import FaltingsCanonicalCartierPoints

/-! # M5b, finite norm formula: primes of a stalk and generalizations

For a scheme `X`, points `y ⤳ x` and the specialization map `ψ : O_{X,x} → O_{X,y}`:
* `normStalk_comap_maximalIdeal`: `ψ⁻¹(m_y)` is the localization at `x` of the prime of `y` in any
  affine chart `U ∋ x`;
* `normStalk_heightOne_point`: every height-one prime of `O_{X,x}` is `ψ⁻¹(m_y)` for a
  codimension-one generalization `y` of `x` (integral `X`);
* `normStalk_point_eq_of_comap_eq`: `y` is determined by `ψ⁻¹(m_y)`;
* `normStalk_localization_equiv`: `(O_{X,x})_{ψ⁻¹(m_y)} ≅ O_{X,y}`, compatibly with `ψ`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace ArithCoh.Faltings.RR
variable {X : Scheme.{0}}

theorem normStalk_germ_spec {U : X.Opens} {x y : X} (hx : x ∈ U) (hy : y ∈ U) (h : y ⤳ x)
    (t : Γ(X, U)) :
    (X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U x hx t) =
      X.presheaf.germ U y hy t := by
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

/-- `ψ⁻¹(m_y)` in an affine chart. -/
theorem normStalk_comap_maximalIdeal {U : X.Opens} (hU : IsAffineOpen U) {x y : X} (hx : x ∈ U)
    (hy : y ∈ U) (h : y ⤳ x) :
    (maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom =
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal.map (X.presheaf.germ U x hx).hom := by
  letI := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  letI := X.presheaf.algebra_section_stalk ⟨y, hy⟩
  haveI := hU.isLocalization_stalk ⟨y, hy⟩
  have hcomp : (X.presheaf.stalkSpecializes h).hom.comp
      (algebraMap Γ(X, U) (X.presheaf.stalk x)) = algebraMap Γ(X, U) (X.presheaf.stalk y) :=
    RingHom.ext (normStalk_germ_spec hx hy h)
  have hJ : ((maximalIdeal (X.presheaf.stalk y)).comap
      (X.presheaf.stalkSpecializes h).hom).comap (algebraMap Γ(X, U) (X.presheaf.stalk x)) =
      (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
    rw [Ideal.comap_comap, hcomp]
    exact IsLocalization.AtPrime.comap_maximalIdeal _ _
  change _ = (hU.primeIdealOf ⟨y, hy⟩).asIdeal.map (algebraMap Γ(X, U) (X.presheaf.stalk x))
  rw [← hJ]
  exact (IsLocalization.map_comap (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _ _).symm

/-- Height-one primes of a stalk come from codimension-one generalizations. -/
theorem normStalk_heightOne_point [IsIntegral X] {x : X} (Q : Ideal (X.presheaf.stalk x))
    [Q.IsPrime] (hQ : Q.height = 1) :
    ∃ (y : X) (h : y ⤳ x), ringKrullDim (X.presheaf.stalk y) = 1 ∧
      (maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom = Q := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  let Q' : Ideal Γ(X, U) := Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))
  haveI : Q'.IsPrime := Ideal.comap_isPrime _ Q
  let y := hU.fromSpec ⟨Q', inferInstance⟩
  have hyU : y ∈ U := ArithCoh.Faltings.CanonicalCartier.frrCanonical_fromSpec_mem hU _
  have hprime : hU.primeIdealOf ⟨y, hyU⟩ = ⟨Q', inferInstance⟩ :=
    ArithCoh.Faltings.CanonicalCartier.frrCanonical_primeIdealOf_fromSpec hU _
  have hyx : y ⤳ x := by
    rw [ArithCoh.Faltings.CanonicalCartier.frrCanonical_specializes_iff hU hyU hxU, hprime]
    change Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x)) ≤ _
    rw [← IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal]
    exact Ideal.comap_mono (le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
  refine ⟨y, hyx, ?_, ?_⟩
  · rw [ArithCoh.Faltings.CanonicalCartier.frrCanonical_stalk_dim_eq_height hU y hyU, hprime]
    change ((Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))).height : WithBot ℕ∞) = 1
    rw [IsLocalization.height_comap (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl Q, hQ]
    rfl
  · rw [normStalk_comap_maximalIdeal hU hxU hyU hyx, hprime]
    exact IsLocalization.map_comap (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ Q

/-- A generalization is determined by the pulled-back maximal ideal. -/
theorem normStalk_point_eq_of_comap_eq [IsIntegral X] {x y y' : X} (h : y ⤳ x) (h' : y' ⤳ x)
    (he : (maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom =
      (maximalIdeal (X.presheaf.stalk y')).comap (X.presheaf.stalkSpecializes h').hom) :
    y = y' := by
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hyU : y ∈ U := h.mem_open U.isOpen hxU
  have hy'U : y' ∈ U := h'.mem_open U.isOpen hxU
  rw [normStalk_comap_maximalIdeal hU hxU hyU h, normStalk_comap_maximalIdeal hU hxU hy'U h'] at he
  letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  have hdisj : ∀ z : X, (hz : z ∈ U) → z ⤳ x → Disjoint
      ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl : Set Γ(X, U))
      ((hU.primeIdealOf ⟨z, hz⟩).asIdeal : Set Γ(X, U)) := by
    intro z hz hzx
    have hle := (ArithCoh.Faltings.CanonicalCartier.frrCanonical_specializes_iff hU hz hxU).mp hzx
    rw [Set.disjoint_left]
    intro r hr hrz
    exact hr (hle hrz)
  have h1 := IsLocalization.comap_map_of_isPrime_disjoint
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨y, hyU⟩).isPrime (hdisj y hyU h)
  have h2 := IsLocalization.comap_map_of_isPrime_disjoint
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨y', hy'U⟩).isPrime (hdisj y' hy'U h')
  change Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) _ =
    Ideal.map (algebraMap Γ(X, U) (X.presheaf.stalk x)) _ at he
  have hP : hU.primeIdealOf ⟨y, hyU⟩ = hU.primeIdealOf ⟨y', hy'U⟩ :=
    PrimeSpectrum.ext (h1.symm.trans ((congrArg _ he).trans h2))
  have := congrArg hU.fromSpec hP
  rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this

/-- `(O_{X,x})_{ψ⁻¹(m_y)} ≅ O_{X,y}`, compatibly with the specialization map. -/
theorem normStalk_localization_equiv {x y : X} (h : y ⤳ x) (J : Ideal (X.presheaf.stalk x))
    [J.IsPrime] (hJ : J = (maximalIdeal (X.presheaf.stalk y)).comap
        (X.presheaf.stalkSpecializes h).hom) :
    ∃ e : Localization.AtPrime J ≃+* X.presheaf.stalk y,
      ∀ s : X.presheaf.stalk x,
        e (algebraMap _ _ s) = (X.presheaf.stalkSpecializes h).hom s := by
  subst hJ
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  have hyU : y ∈ U := h.mem_open U.isOpen hxU
  set Q := (maximalIdeal (X.presheaf.stalk y)).comap (X.presheaf.stalkSpecializes h).hom with hQ
  let T := Localization.AtPrime Q
  letI := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI := hU.isLocalization_stalk ⟨x, hxU⟩
  letI := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  haveI := hU.isLocalization_stalk ⟨y, hyU⟩
  have hcomp : (X.presheaf.stalkSpecializes h).hom.comp
      (algebraMap Γ(X, U) (X.presheaf.stalk x)) = algebraMap Γ(X, U) (X.presheaf.stalk y) :=
    RingHom.ext (normStalk_germ_spec hxU hyU h)
  have hQc : Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x)) =
      (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [hQ, Ideal.comap_comap, hcomp]
    exact IsLocalization.AtPrime.comap_maximalIdeal _ _
  have hT := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl T Q
  haveI hT' : IsLocalization (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl T := by
    unfold IsLocalization.AtPrime at hT
    have hM : (Q.comap (algebraMap Γ(X, U) (X.presheaf.stalk x))).primeCompl =
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl :=
      Submonoid.ext fun r => by simp only [Ideal.mem_primeCompl_iff, hQc]
    rwa [hM] at hT
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl T
    (X.presheaf.stalk y)
  refine ⟨e.toRingEquiv, fun s => ?_⟩
  have hext : (e.toRingEquiv.toRingHom.comp (algebraMap (X.presheaf.stalk x) T)) =
      (X.presheaf.stalkSpecializes h).hom := by
    apply IsLocalization.ringHom_ext (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    rw [hcomp]
    ext r
    change e (algebraMap Γ(X, U) T r) = _
    rw [AlgEquiv.commutes]
  exact congrArg (fun φ : X.presheaf.stalk x →+* X.presheaf.stalk y => φ s) hext

end ArithCoh.Faltings.RR
