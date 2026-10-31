import RequestProject.Deligne.ProjChart
import RequestProject.Deligne.DimOne
import RequestProject.Deligne.FormAvoid
import RequestProject.Deligne.ChartFiniteTorsionFree
import Mathlib.RingTheory.Jacobson.Ring

/-!
# A06 M13: a `ℙ¹`-chart of `X_σ`, and FRR's `ArakelovAlgebraicSerreDualityRank` from `hSmooth` and `e`

`G = embσ : X_σ → ℙᴺ_{𝓞 K}` (affine). `Wᵢ = G⁻¹D₊(Xᵢ)` cover `X_σ`; `uᵢⱼ = Xⱼ/Xᵢ ∈ Γ(Wᵢ)`.
* `exists_forms`: integer linear forms `ℓ₀ = Σ cⱼXⱼ`, `ℓ₁ = Σ dⱼXⱼ` with no common zero on `X_σ`
  (`AV.exists_cover`, with dimension one from `D1.finite_primes` and `hSmooth`);
* `chart`: the `SchemeP1Chart` `U = X_σ ∩ D₊(ℓ₀)`, `V = X_σ ∩ D₊(ℓ₁)`, `x = ℓ₁/ℓ₀`;
* **`arakelovAlgebraicSerreDualityRank_proof C σ hSmooth e`**: FRR's exact conclusion, inputs `hSmooth`
  and FRR's `e = omegaAdjKaehlerIso C σ hSmooth`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.Archimedean ArithCoh.RelativeCanonical
namespace ArithCoh.Deligne.A06.XC

section ring
variable {X : Scheme} {k : Type} [Field k] (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]

lemma finiteType_sec {U : X.Opens} (hU : IsAffineOpen U) : Algebra.FiniteType k (Sec (baseHom f) U) := by
  have H : (f.appLE ⊤ U (by simp)).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩
      (by simp)
  have : (algebraMap k (Sec (baseHom f) U)).FiniteType := by
    change (baseSecHom (baseHom f) U).FiniteType
    rw [LC.algebraMap_sec_eq f]
    exact H.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  exact RingHom.finiteType_algebraMap.mp this

end ring

lemma res_surj {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (Q : Ideal A)
    [Q.IsMaximal] : Function.Surjective (algebraMap ℂ (A ⧸ Q)) := by
  letI := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType ℂ (A ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ Q) Ideal.Quotient.mk_surjective
  haveI := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ Q)
  haveI : Algebra.IsIntegral ℂ (A ⧸ Q) := Algebra.IsIntegral.of_finite ℂ _
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ) (K := A ⧸ Q)).2

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- `X_σ → ℙᴺ_{𝓞 K}`. -/
def embσ : complexFibre C σ ⟶ ArithCoh.Projective.space (𝓞 K) C.dimension :=
  complexFibreι C σ ≫ C.embedding

instance : IsAffineHom (embσ C σ) := by
  haveI := C.closed
  haveI : IsAffineHom (complexFibreToGeneric C σ) := MorphismProperty.pullback_fst _ _ inferInstance
  haveI : IsAffineHom (genericFibreι C) := MorphismProperty.pullback_fst _ _ inferInstance
  unfold embσ complexFibreι
  infer_instance

local notation "𝒜" => ArithCoh.Projective.grading (𝓞 K) C.dimension

lemma hX (i : Fin (C.dimension + 1)) : (MvPolynomial.X i : MvPolynomial _ (𝓞 K)) ∈ 𝒜 1 :=
  ArithCoh.Projective.coordinate_mem (𝓞 K) C.dimension i

/-- The linear form `Σⱼ cⱼ Xⱼ`. -/
def lin (c : Fin (C.dimension + 1) → ℤ) : MvPolynomial (Fin (C.dimension + 1)) (𝓞 K) :=
  ∑ j, c j • MvPolynomial.X j

lemma lin_mem (c : Fin (C.dimension + 1) → ℤ) : lin C c ∈ 𝒜 1 :=
  Submodule.sum_mem _ fun j _ => zsmul_mem (hX C j) _

/-- `Wᵢ = X_σ ∩ D₊(Xᵢ)`. -/
def W (i : Fin (C.dimension + 1)) : (complexFibre C σ).Opens :=
  embσ C σ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X i)

lemma W_affine (i : Fin (C.dimension + 1)) : IsAffineOpen (W C σ i) :=
  (Proj.isAffineOpen_basicOpen _ _ (hX C i) one_pos).preimage _

lemma iSup_W : ⨆ i, W C σ i = ⊤ := by
  have h := ArithCoh.Projective.standardOpen_covers (𝓞 K) C.dimension
  unfold W
  rw [← Scheme.Hom.preimage_iSup]
  exact (congrArg (embσ C σ ⁻¹ᵁ ·) h).trans (Scheme.Hom.preimage_top _)

/-- `uᵢⱼ = Xⱼ/Xᵢ` on `Wᵢ`. -/
def u (i j : Fin (C.dimension + 1)) : Sec (baseHom (complexFibreMap C σ)) (W C σ i) :=
  (embσ C σ).app _ (PC.ratio 𝒜 (hX C i) (hX C j))

lemma u_self (i : Fin (C.dimension + 1)) : u C σ i i = 1 := by
  simp only [u, PC.ratio, PC.isLocalizationElem_self, map_one]

lemma form_eq (c : Fin (C.dimension + 1) → ℤ) (i : Fin (C.dimension + 1)) :
    AV.form (u C σ) c i = (embσ C σ).app _ (PC.ratio 𝒜 (hX C i) (lin_mem C c)) := by
  rw [PC.ratio, show HomogeneousLocalization.Away.isLocalizationElem (hX C i) (lin_mem C c) = _ from
    PC.isLocalizationElem_sum 𝒜 (hX C i) c _ (hX C) (lin_mem C c)]
  simp only [map_sum, AV.form, u, PC.ratio, zsmul_eq_mul, map_mul, map_intCast]

lemma basicOpen_form (c : Fin (C.dimension + 1) → ℤ) (i : Fin (C.dimension + 1)) :
    (complexFibre C σ).basicOpen (AV.form (u C σ) c i) =
      embσ C σ ⁻¹ᵁ (Proj.basicOpen 𝒜 (MvPolynomial.X i) ⊓ Proj.basicOpen 𝒜 (lin C c)) := by
  rw [form_eq, ← Scheme.preimage_basicOpen, PC.basicOpen_ratio]

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include hSmooth in
/-- **Two linear forms with no common zero on `X_σ`** (integer coefficients): `ℓ₀/Xᵢ` avoids
the minimal primes of every `Γ(Wᵢ)`, and `ℓ₁` avoids the finitely many primes of `V(ℓ₀/Xᵢ)`. -/
theorem exists_forms : ∃ c d : Fin (C.dimension + 1) → ℤ,
    embσ C σ ⁻¹ᵁ Proj.basicOpen 𝒜 (lin C c) ⊔ embσ C σ ⁻¹ᵁ Proj.basicOpen 𝒜 (lin C d) = ⊤ := by
  haveI := complexFibreMap_isProper C σ
  haveI : ∀ i, Algebra.FiniteType ℂ (Sec (baseHom (complexFibreMap C σ)) (W C σ i)) := fun i =>
    finiteType_sec (complexFibreMap C σ) (W_affine C σ i)
  haveI : ∀ i, IsNoetherianRing (Sec (baseHom (complexFibreMap C σ)) (W C σ i)) := fun i =>
    Algebra.FiniteType.isNoetherianRing ℂ _
  obtain ⟨c, d, hcd⟩ := AV.exists_cover (u C σ) ℂ (fun i => ⟨i, u_self C σ i⟩)
    (fun i a ha => D1.finite_primes (LC.complexFibre_locCyc C σ hSmooth (W_affine C σ i))
      (fun Q _ => res_surj Q) a ha)
  refine ⟨c, d, eq_top_iff.mpr ?_⟩
  rw [← iSup_W C σ]
  refine iSup_le fun i => ?_
  have h := (W_affine C σ i).self_le_iSup_basicOpen_iff.mpr (hcd i)
  refine h.trans (iSup_le fun ⟨a, ha⟩ => ?_)
  rcases ha with rfl | ha
  · rw [basicOpen_form]
    exact (Scheme.Hom.preimage_mono _ inf_le_right).trans le_sup_left
  · obtain rfl := Set.mem_singleton_iff.mp ha
    change (complexFibre C σ).basicOpen (AV.form (u C σ) d i) ≤ _
    rw [basicOpen_form]
    exact (Scheme.Hom.preimage_mono _ inf_le_right).trans le_sup_right

/-- **The `ℙ¹`-chart of `X_σ`**: `U = X_σ ∩ D₊(ℓ₀)`, `V = X_σ ∩ D₊(ℓ₁)`, `x = ℓ₁/ℓ₀`. -/
def chart : SchemeP1Chart (baseHom (complexFibreMap C σ)) :=
  PC.chartOfForms 𝒜 (lin_mem C (exists_forms C σ hSmooth).choose)
    (lin_mem C (exists_forms C σ hSmooth).choose_spec.choose) (baseHom (complexFibreMap C σ))
    (embσ C σ) (exists_forms C σ hSmooth).choose_spec.choose_spec

end ArithCoh.Deligne.A06.XC

namespace ArithCoh.Deligne.A06

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- **FRR's `ArakelovAlgebraicSerreDualityRank`**, from `hSmooth` and FRR's
`e = omegaAdjKaehlerIso C σ hSmooth` only: the chart is constructed (`XC.chart`). -/
theorem arakelovAlgebraicSerreDualityRank_proof
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (e : complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ))
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_schemeChart C σ hSmooth
    (XC.chart C.toProjectiveFlatRelativeCurve σ hSmooth) e

end ArithCoh.Deligne.A06
