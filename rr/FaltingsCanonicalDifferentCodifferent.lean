import FaltingsRRActualResidueGlobalTraceProduct

/-! M13 / A07, finite part (K lane): the global residue H⁰ image of a horizontal
prime divisor E is the codifferent (trace dual, i.e. 𝔇⁻¹) of the order
O_E = `actualHorizontalTraceOrder`.

* `frrCanonicalTraceDual_localize`: for a finitely generated R-lattice M in a
  finite field extension L/K and a localization A of R, the A-span of the
  R-trace dual of M is the A-trace dual of the A-span of M.
* `frrCanonicalResidueH0Image_eq_codifferent`: the literal native residue H⁰ image
  (at any residue chart) equals `traceDual (𝓞 K) K (1 : Submodule O_E L)`.
  It is glued from the local identities
  `actualHorizontalResidueH0Image_arithmetic_traceDual` at every maximal ideal. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace FrrCanonicalCodifferent

variable {R A K L : Type*} [CommRing R] [CommRing A] [Field K] [Field L]
  [Algebra R A] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
  [Algebra K L] [Algebra R L] [Algebra A L] [IsScalarTower R K L] [IsScalarTower A K L]

/-- The R-trace dual set of a set of `L`. -/
def frrCanonicalTraceDualSet (R K : Type*) {L : Type*} [CommRing R] [Field K] [Field L]
    [Algebra R K] [Algebra K L] (M : Set L) : Set L :=
  {x | ∀ m ∈ M, Algebra.trace K L (x * m) ∈ (algebraMap R K).range}

omit [Algebra R L] [IsScalarTower R K L] in
theorem frrCanonical_range_smul_mem (a : A) (y : K) (hy : y ∈ (algebraMap A K).range) :
    algebraMap A K a * y ∈ (algebraMap A K).range := by
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, map_mul _ _ _⟩

omit [Algebra R L] [IsScalarTower R K L] in
theorem frrCanonical_trace_smul (a : A) (x m : L) :
    Algebra.trace K L (x * (a • m)) = algebraMap A K a * Algebra.trace K L (x * m) := by
  rw [← algebraMap_smul K a m, mul_smul_comm, map_smul, smul_eq_mul]

omit [Algebra R L] [IsScalarTower R K L] in
theorem frrCanonical_trace_smul_left (a : A) (x m : L) :
    Algebra.trace K L ((a • x) * m) = algebraMap A K a * Algebra.trace K L (x * m) := by
  rw [← algebraMap_smul K a x, smul_mul_assoc, map_smul, smul_eq_mul]

omit [Algebra A L] [IsScalarTower A K L] in
theorem frrCanonical_trace_smul_R (a : R) (x m : L) :
    Algebra.trace K L ((a • x) * m) = algebraMap R K a * Algebra.trace K L (x * m) := by
  rw [← algebraMap_smul K a x, smul_mul_assoc, map_smul, smul_eq_mul]

variable [IsScalarTower R A L]

omit [IsScalarTower R K L] [IsScalarTower R A L] in
/-- Easy inclusion: the A-span of the R-dual pairs A-integrally with the A-span. -/
theorem frrCanonicalTraceDual_span_le (M : Submodule R L) (x : L)
    (hx : x ∈ Submodule.span A (frrCanonicalTraceDualSet R K (M : Set L))) :
    x ∈ frrCanonicalTraceDualSet A K (Submodule.span A (M : Set L) : Set L) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨r, hr⟩ := hx m hm
      exact ⟨algebraMap R A r, by rw [← IsScalarTower.algebraMap_apply, hr]⟩
    | zero => exact ⟨0, by simp⟩
    | add m n _ _ ihm ihn =>
      rw [mul_add, map_add]
      exact Subring.add_mem _ ihm ihn
    | smul a m _ ih =>
      rw [frrCanonical_trace_smul]
      exact frrCanonical_range_smul_mem a _ ih
  | zero =>
    intro m _
    exact ⟨0, by simp⟩
  | add x y _ _ ihx ihy =>
    intro m hm
    rw [add_mul, map_add]
    exact Subring.add_mem _ (ihx m hm) (ihy m hm)
  | smul a x _ ih =>
    intro m hm
    rw [frrCanonical_trace_smul_left]
    exact frrCanonical_range_smul_mem a _ (ih m hm)

omit [Algebra R L] [Algebra A L] [IsScalarTower R K L] [IsScalarTower A K L]
  [IsScalarTower R A L] in
/-- Clearing denominators on a finite set of trace values. -/
theorem frrCanonical_common_denominator (S : Submonoid R) [IsLocalization S A]
    (x : L) (s : Finset L)
    (hs : ∀ m ∈ s, Algebra.trace K L (x * m) ∈ (algebraMap A K).range) :
    ∃ d ∈ S, ∀ m ∈ s, algebraMap R K d * Algebra.trace K L (x * m) ∈ (algebraMap R K).range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, fun m hm => absurd hm (Finset.notMem_empty m)⟩
  | insert m s hms ih =>
    obtain ⟨d, hdS, hd⟩ := ih (fun n hn => hs n (Finset.mem_insert_of_mem hn))
    obtain ⟨a, ha⟩ := hs m (Finset.mem_insert_self m s)
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.mk'_surjective S a
    change IsLocalization.mk' A r t = a at hrt
    refine ⟨d * t, S.mul_mem hdS t.2, ?_⟩
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · refine ⟨d * r, ?_⟩
      rw [← ha, ← hrt, (algebraMap R K).map_mul, (algebraMap R K).map_mul, mul_assoc,
        IsScalarTower.algebraMap_apply R A K t, ← (algebraMap A K).map_mul,
        IsLocalization.mk'_spec' A r t, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨b, hb⟩ := hd n hn
      refine ⟨t * b, ?_⟩
      rw [(algebraMap R K).map_mul, (algebraMap R K).map_mul, hb]
      ring

/-- **Localization of the trace dual.** For a finitely generated R-lattice M, the
A-span of its R-trace dual is the A-trace dual of its A-span. -/
theorem frrCanonicalTraceDual_localize (S : Submonoid R) [IsLocalization S A]
    (M : Submodule R L) (hM : M.FG) (x : L) :
    x ∈ Submodule.span A (frrCanonicalTraceDualSet R K (M : Set L)) ↔
      x ∈ frrCanonicalTraceDualSet A K (Submodule.span A (M : Set L) : Set L) := by
  refine ⟨frrCanonicalTraceDual_span_le M x, fun hx => ?_⟩
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨d, hdS, hd⟩ := frrCanonical_common_denominator S x s (fun m hm =>
    hx m (Submodule.subset_span (Submodule.subset_span hm)))
  have hdx : d • x ∈ frrCanonicalTraceDualSet R K ((Submodule.span R (s : Set L) : Set L)) := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem m hm =>
      rw [frrCanonical_trace_smul_R]
      exact hd m hm
    | zero => exact ⟨0, by simp⟩
    | add m n _ _ ihm ihn =>
      rw [mul_add, map_add]
      exact Subring.add_mem _ ihm ihn
    | smul a m _ ih =>
      rw [← algebraMap_smul K a m, mul_smul_comm, map_smul, smul_eq_mul]
      obtain ⟨b, hb⟩ := ih
      exact ⟨a * b, by rw [(algebraMap R K).map_mul, hb]⟩
  obtain ⟨u, hu⟩ := IsLocalization.map_units A (⟨d, hdS⟩ : S)
  have hx' : x = ((u⁻¹ : Aˣ) : A) • (d • x) := by
    rw [← algebraMap_smul A d x, smul_smul]
    change x = (((u⁻¹ : Aˣ) : A) * algebraMap R A d) • x
    rw [← hu, Units.inv_mul, one_smul]
  rw [hx']
  exact Submodule.smul_mem _ _ (Submodule.subset_span hdx)

end FrrCanonicalCodifferent

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance frrCanonicalCodifferentGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- The codifferent 𝔇⁻¹ of the order O_E = `actualHorizontalTraceOrder` (its
`𝓞 K`-trace dual in the generic field L), as an `𝓞 K`-submodule of L. -/
def frrCanonicalCodifferent :
    Submodule (𝓞 K) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  (Submodule.traceDual (𝓞 K) K
    (1 : Submodule (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E)
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))).restrictScalars (𝓞 K)

theorem frrCanonical_mem_codifferent_iff
    (x : primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :
    x ∈ frrCanonicalCodifferent C E ↔
      x ∈ FrrCanonicalCodifferent.frrCanonicalTraceDualSet (𝓞 K) K
        (((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule :
          Submodule (𝓞 K) _) : Set (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  change x ∈ Submodule.traceDual (𝓞 K) K _ ↔ _
  rw [Submodule.mem_traceDual]
  constructor
  · intro h m hm
    simpa only [Algebra.traceForm_apply] using h m (Submodule.mem_one.mpr ⟨⟨m, hm⟩, rfl⟩)
  · intro h a ha
    obtain ⟨b, rfl⟩ := Submodule.mem_one.mp ha
    simpa only [Algebra.traceForm_apply] using h b b.2

/-- **A07 (finite, lattice form).** The literal native residue H⁰ image of the
horizontal prime E equals the codifferent 𝔇⁻¹ of the order O_E, at every residue chart. -/
theorem frrCanonicalResidueH0Image_eq_codifferent
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] :
    actualHorizontalResidueH0Image C E k V hV hj ha = frrCanonicalCodifferent C E := by
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let f : ∀ (P : Ideal (𝓞 K)) [P.IsMaximal], L →ₗ[𝓞 K] L := fun _ _ => LinearMap.id
  refine @Submodule.eq_of_localization_maximal (𝓞 K) L _ _ _
    (fun P _ => Localization.AtPrime P) _ _ _ (fun _ _ => L) _ _ _ _
    f (fun P _ => isLocalizedModule_id P.primeCompl L (Localization.AtPrime P)) _ _ ?_
  intro P hP
  let A := Localization.AtPrime P
  have hPne : P ≠ ⊥ := (P.bot_lt_of_maximal (RingOfIntegers.not_isField K)).ne'
  simp only [Submodule.localized'_eq_span, f, LinearMap.id_coe, Set.image_id]
  have hJ := actualHorizontalResidueH0Image_arithmetic_traceDual C E P hPne k V hV hj ha
  have hI := actualHorizontalTraceOrder_one_local_span C E P
  rw [hJ]
  ext x
  have hfg : ((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule :
      Submodule (𝓞 K) L).FG := by
    exact Module.Finite.iff_fg.mp
      (actualHorizontalTraceOrder_finite C.toProjectiveFlatRelativeCurve E)
  have hloc := FrrCanonicalCodifferent.frrCanonicalTraceDual_localize (A := A) (K := K)
    P.primeCompl _ hfg x
  have hset : (frrCanonicalCodifferent C E : Set L) =
      FrrCanonicalCodifferent.frrCanonicalTraceDualSet (𝓞 K) K
        (((actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule :
          Submodule (𝓞 K) L) : Set L) := by
    ext y
    exact frrCanonical_mem_codifferent_iff C E y
  rw [hset, hloc]
  change x ∈ Submodule.traceDual A K _ ↔ _
  rw [Submodule.mem_traceDual]
  constructor
  · intro h m hm
    have hm' : m ∈ (1 : Submodule (actualHorizontalLocalTraceOrder
        C.toProjectiveFlatRelativeCurve E P) L).restrictScalars A := by
      rw [hI]
      exact hm
    exact h m hm'
  · intro h m hm
    have hm' : m ∈ (1 : Submodule (actualHorizontalLocalTraceOrder
        C.toProjectiveFlatRelativeCurve E P) L).restrictScalars A := hm
    rw [hI] at hm'
    exact h m hm'

end ArithCoh.Faltings.RiemannRochConstruction
