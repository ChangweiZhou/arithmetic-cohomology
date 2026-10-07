module
public import RequestProject.Parshin.PrymTriple.Repair
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed IsDiscreteValuationRing
variable {R : Type*} [CommRing R]

theorem fitting_top_of_surjective {n m : ℕ} (M : Matrix (Fin n) (Fin m) R)
    (h : Function.Surjective M.mulVec) : Envelope.minorIdeal M=⊤ := by
  rw [PrymUniversal.minorIdeal_eq_imageIdeal,LinearMap.range_eq_top.mpr h]
  apply Ideal.eq_top_of_isUnit_mem (x:=1)
  · apply Ideal.subset_span
    exact ⟨1,(by intro j; trivial),Matrix.det_one⟩
  · exact isUnit_one

variable [IsDomain R] [IsDiscreteValuationRing R]

theorem fixed_not_surjective (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : ¬Function.Surjective (fixedStable r b).mulVec := by
  intro hs
  let y : Fin 6 → R := Pi.single 5 1
  obtain ⟨v,hv⟩ := hs y
  have hz : r ∣ y 5 :=
    (even_odd_image _ fixedEvenSelection 5 r (fixed_even_unit r hr b h)
      (by intro j; fin_cases j <;> simp [fixedEvenSelection,fixed_odd_row])
      (fixed_odd_column r b) (by intro j; rw [fixed_odd_row]; split_ifs <;> simp) y).mp ⟨v,hv⟩
  apply hr
  exact isUnit_iff_dvd_one.mpr (by simpa [y] using hz)

theorem repaired_fitting (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Envelope.minorIdeal (repairedStable r b)=⊤ :=
  fitting_top_of_surjective _ (repaired_surjective r hr b h)

theorem full_repair_fitting (r : R) (hr : ¬IsUnit r) (b : Fin 8 → R)
    (h : Separated b failureCluster) : Envelope.minorIdeal (fullRepairStable r b)=⊤ :=
  fitting_top_of_surjective _ (full_repair_surjective r hr b h)
end ArithCoh.Parshin.PrymTriple
