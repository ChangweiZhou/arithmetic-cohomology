module

public import RequestProject.ProjectiveTwists.LocalizedDegree

/-!
# Genuine further-localization maps on integer-degree pieces

These maps are the actual localization homomorphisms, restricted to homogeneous
fraction modules. They are semilinear over Mathlib's existing `awayMap` on the
degree-zero ring. Identity and composition are proved for ambient maps.
-/

@[expose] public section
noncomputable section
open HomogeneousLocalization SetLike
namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The actual localization map when the inverted target is divisible by the source. -/
def awayLocalizationMap {f x : A} (h : f ∣ x) : Localization.Away f →+* Localization.Away x :=
  Localization.awayLift (algebraMap A _) f
    (isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit x))

@[simp] theorem awayLocalizationMap_algebraMap {f x : A} (h : f ∣ x) (a : A) :
    awayLocalizationMap h (algebraMap A (Localization.Away f) a) =
      algebraMap A (Localization.Away x) a := by
  simp [awayLocalizationMap]

/-- The identity localization map is actually the identity. -/
theorem awayLocalizationMap_id (f : A) : awayLocalizationMap (dvd_refl f) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  simp

/-- Repeated localization is the same actual map as direct localization. -/
theorem awayLocalizationMap_comp {f x y : A} (h : f ∣ x) (k : x ∣ y) :
    (awayLocalizationMap k).comp (awayLocalizationMap h) = awayLocalizationMap (h.trans k) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  ext a
  simp

/-- The actual fraction rule a/f^k ↦ ag^k/x^k when x=fg. -/
theorem awayLocalizationMap_mk {f g x : A} (hx : x = f * g) (a : A) (k : ℕ) :
    awayLocalizationMap (show f ∣ x from ⟨g, hx⟩)
      (Localization.mk a ⟨f ^ k, k, rfl⟩) =
      (Localization.mk (a * g ^ k) ⟨x ^ k, k, rfl⟩ : Localization.Away x) := by
  have hinv : algebraMap A (Localization.Away x) f *
      (Localization.mk g (⟨f * g, 1, by simp [hx]⟩ : Submonoid.powers x)) = 1 := by
    rw [← Algebra.smul_def, Localization.smul_mk]
    exact Localization.mk_self ⟨f * g, _⟩
  unfold awayLocalizationMap
  rw [Localization.awayLift_mk (hv := hinv), ← Algebra.smul_def,
    Localization.mk_pow, Localization.smul_mk]
  subst x
  rfl

/-- Further localization preserves the actual integer degree. -/
theorem awayLocalizationMap_degree {f g x : A} {e : ℕ} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) {n : ℤ} {z : Localization.Away f}
    (hz : IsLocalizedDegree 𝒜 (Submonoid.powers f) n z) :
    IsLocalizedDegree 𝒜 (Submonoid.powers x) n
      (awayLocalizationMap (show f ∣ x from ⟨g, hx⟩) z) := by
  rcases hz with rfl | ⟨a, ⟨b, k, rfl⟩, i, j, ha, hb, hij, rfl⟩
  · exact Or.inl (map_zero _)
  rw [awayLocalizationMap_mk hx]
  refine Or.inr ⟨a * g ^ k, ⟨x ^ k, k, rfl⟩, i + k • e, j + k • e,
    SetLike.mul_mem_graded ha (SetLike.pow_mem_graded k hg), ?_, ?_, rfl⟩
  · change x ^ k ∈ 𝒜 (j + k • e)
    rw [hx, mul_pow]
    exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded k hg)
  · simp only [Nat.cast_add]
    omega

/-- Compatibility with Mathlib's canonical degree-zero homogeneous localization map. -/
theorem awayLocalizationMap_val {f g x : A} {e : ℕ} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (a : Away 𝒜 f) :
    awayLocalizationMap (show f ∣ x from ⟨g, hx⟩) a.val =
      (HomogeneousLocalization.awayMap 𝒜 hg hx a).val :=
  (HomogeneousLocalization.val_awayMap 𝒜 hg hx a).symm

/-- The genuine degree-n restriction, semilinear over the existing degree-zero map. -/
def localizedDegreeRestriction {f g x : A} {e : ℕ} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (n : ℤ) :
    localizedDegree 𝒜 (Submonoid.powers f) n →ₛₗ[HomogeneousLocalization.awayMap 𝒜 hg hx]
      localizedDegree 𝒜 (Submonoid.powers x) n where
  toFun z := ⟨awayLocalizationMap (show f ∣ x from ⟨g, hx⟩) z.val,
    awayLocalizationMap_degree 𝒜 hg hx z.property⟩
  map_add' z w := Subtype.ext (map_add _ _ _)
  map_smul' r z := Subtype.ext (by
    change awayLocalizationMap (show f ∣ x from ⟨g, hx⟩) (r.val * z.val) =
      (HomogeneousLocalization.awayMap 𝒜 hg hx r).val * _
    rw [map_mul, awayLocalizationMap_val 𝒜 hg hx])

/-- The restriction sends a degree-n fraction by the actual ambient localization. -/
theorem localizedDegreeRestriction_val {f g x : A} {e : ℕ} (hg : g ∈ 𝒜 e)
    (hx : x = f * g) (n : ℤ) (z : localizedDegree 𝒜 (Submonoid.powers f) n) :
    (localizedDegreeRestriction 𝒜 hg hx n z).val =
      awayLocalizationMap (show f ∣ x from ⟨g, hx⟩) z.val := rfl

/-- Identity restriction on the actual degree-n module. -/
theorem localizedDegreeRestriction_id (f : A) (n : ℤ)
    (z : localizedDegree 𝒜 (Submonoid.powers f) n) :
    localizedDegreeRestriction 𝒜 (SetLike.one_mem_graded 𝒜) (mul_one f).symm n z = z := by
  apply Subtype.ext
  change awayLocalizationMap (dvd_refl f) z.val = z.val
  rw [awayLocalizationMap_id]
  rfl

/-- Repeated actual degree-n restriction agrees with direct restriction. -/
theorem localizedDegreeRestriction_comp {f g h x y : A} {e d : ℕ}
    (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 d) (hx : x = f * g) (hy : y = x * h)
    (n : ℤ) (z : localizedDegree 𝒜 (Submonoid.powers f) n) :
    localizedDegreeRestriction 𝒜 hh hy n (localizedDegreeRestriction 𝒜 hg hx n z) =
      localizedDegreeRestriction 𝒜 (SetLike.mul_mem_graded hg hh)
        (show y = f * (g * h) by rw [hy, hx, mul_assoc]) n z := by
  apply Subtype.ext
  exact congrArg (fun q : Localization.Away f →+* Localization.Away y => q z.val)
    (awayLocalizationMap_comp (show f ∣ x from ⟨g, hx⟩) (show x ∣ y from ⟨h, hy⟩))

end ArithCoh.ProjectiveTwists
