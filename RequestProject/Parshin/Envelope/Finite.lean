module
public import RequestProject.Parshin.PrymDesign.Fitting
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Envelope
open IsDiscreteValuationRing

/-- All maximal selections, including repeated-column selections (whose
zero determinants cannot improve the minimum). -/
def minorIdeal {R : Type*} [CommRing R] {r m : ℕ} (A : Matrix (Fin r) (Fin m) R) : Ideal R :=
  Ideal.span (Set.range (fun s : Fin r → Fin m => (A.submatrix id s).det))

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- The DVR ideal order is the minimum over *all* maximal minors, not just
whole Prym-pair selections. This also covers an identically zero packet. -/
theorem minor_order_attained {r m : ℕ} [Nonempty (Fin r → Fin m)]
    (A : Matrix (Fin r) (Fin m) R) : ∃ s : Fin r → Fin m,
    addVal R (Submodule.IsPrincipal.generator (minorIdeal A)) =
      addVal R ((A.submatrix id s).det) ∧
    ∀ t, addVal R ((A.submatrix id s).det) ≤ addVal R ((A.submatrix id t).det) := by
  classical
  obtain ⟨s,_,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin r → Fin m))
    (fun s => addVal R ((A.submatrix id s).det)) Finset.univ_nonempty
  have hlow : minorIdeal A ≤ Ideal.span {(A.submatrix id s).det} := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact addVal_le_iff_dvd.mp (hmin t (Finset.mem_univ t))
  have hgs : addVal R (Submodule.IsPrincipal.generator (minorIdeal A)) ≤
      addVal R ((A.submatrix id s).det) := by
    apply addVal_le_iff_dvd.mpr
    apply (Submodule.IsPrincipal.mem_iff_generator_dvd (minorIdeal A)).mp
    exact Ideal.subset_span (Set.mem_range.mpr ⟨s,rfl⟩)
  have hsg : addVal R ((A.submatrix id s).det) ≤
      addVal R (Submodule.IsPrincipal.generator (minorIdeal A)) := by
    apply addVal_le_iff_dvd.mpr
    apply Ideal.mem_span_singleton.mp
    exact hlow (Submodule.IsPrincipal.generator_mem (minorIdeal A))
  exact ⟨s,le_antisymm hgs hsg,fun t => hmin t (Finset.mem_univ t)⟩

/-- Adding generator columns enlarges the ideal and decreases its order. -/
theorem redundancy_order {r m n : ℕ} (A : Matrix (Fin r) (Fin m) R)
    (B : Matrix (Fin r) (Fin n) R) (j : Fin m → Fin n)
    (h : B.submatrix id j=A) :
    addVal R (Submodule.IsPrincipal.generator (minorIdeal B)) ≤
      addVal R (Submodule.IsPrincipal.generator (minorIdeal A)) := by
  have hI : minorIdeal A ≤ minorIdeal B := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    have he : A.submatrix id s=B.submatrix id (j ∘ s) := by
      rw [← h]; rfl
    change (A.submatrix id s).det ∈ minorIdeal B
    rw [he]
    exact Ideal.subset_span (Set.mem_range.mpr ⟨j ∘ s,rfl⟩)
  apply addVal_le_iff_dvd.mpr
  apply (Submodule.IsPrincipal.mem_iff_generator_dvd (minorIdeal B)).mp
  exact hI (Submodule.IsPrincipal.generator_mem (minorIdeal A))

/-- The new generic ideal specializes to the existing concrete Prym ideal. -/
theorem prym_minorIdeal (A : Matrix (Fin 6) (Fin 189) R) :
    minorIdeal A=PrymPair.packetMinorIdeal A := rfl
end ArithCoh.Parshin.Envelope
