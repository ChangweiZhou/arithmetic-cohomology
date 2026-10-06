module
public import RequestProject.Parshin.PrymMixed.Bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymBoundary
variable {R : Type*} [CommRing R]

def clusterCoordinates : Fin 8 → R := ![0,7,14,21,28,35,42,1]

theorem cluster_coordinates_cast (i : Fin 8) :
    ((clusterCoordinates (R := ℤ) i : ℤ) : R)=clusterCoordinates (R := R) i := by
  fin_cases i <;> simp [clusterCoordinates]

theorem cluster_first_ideal : evaluationIdeal (clusterCoordinates (R := R)) 0=Ideal.span {(7:R)} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨z,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    have hd : ∀ z : PairIndex, (7:ℤ) ∣
        (0-clusterCoordinates (R := ℤ) z.val.1)*(0-clusterCoordinates (R := ℤ) z.val.2) := by decide
    obtain ⟨n,hn⟩ := hd z
    refine ⟨(n:R),?_⟩
    have hh := congrArg (Int.castRingHom R) hn
    change (((0-clusterCoordinates (R := ℤ) z.val.1)*(0-clusterCoordinates (R := ℤ) z.val.2) : ℤ) : R)=((7*n : ℤ) : R) at hh
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_zero,cluster_coordinates_cast,Int.cast_ofNat] using hh
  · apply Ideal.span_le.mpr
    rintro x (rfl : x=7)
    have hm := eval_generator_mem (clusterCoordinates (R := R)) 0 1 7 (by decide)
    simpa [clusterCoordinates] using hm

theorem cluster_second_ideal : evaluationIdeal (clusterCoordinates (R := R)) 1=⊤ := by
  let I := evaluationIdeal (clusterCoordinates (R := R)) 1
  have h6 : (-6:R) ∈ I := by
    have hh := eval_generator_mem (clusterCoordinates (R := R)) 1 0 1 (by decide)
    convert hh using 1 <;> simp [I,clusterCoordinates] <;> ring
  have h13 : (-13:R) ∈ I := by
    have hh := eval_generator_mem (clusterCoordinates (R := R)) 1 0 2 (by decide)
    convert hh using 1 <;> simp [I,clusterCoordinates] <;> ring
  have hh : (-1:R) ∈ I := by
    convert I.sub_mem h13 (I.smul_mem (2:R) h6) using 1 <;> simp only [smul_eq_mul] <;> ring
  exact Ideal.eq_top_of_isUnit_mem I hh isUnit_one.neg

theorem cluster_full_minor_ideal : Envelope.minorIdeal (fullFinMatrix (clusterCoordinates (R := R)))=
    Ideal.span {(7:R)} := by
  rw [full_minor_ideal_product (clusterCoordinates (R := R)) 0 7 (by decide)
    (by simp [clusterCoordinates]),show clusterCoordinates (R := R) 0=0 by rfl,
    show clusterCoordinates (R := R) 7=1 by rfl,cluster_first_ideal,cluster_second_ideal,Ideal.mul_top]

/-- The exact cokernel over every coefficient ring, before any localization. -/
def clusterCokernelEquiv :
    ((Fin 6 → R) ⧸ LinearMap.range (fullPacket (clusterCoordinates (R := R))).mulVecLin) ≃ₗ[R]
      R ⧸ Ideal.span {(7:R)} := by
  let e := rawCokernelEquiv (clusterCoordinates (R := R)) 0 7 (by decide)
    (by simp [clusterCoordinates])
  have h0 : evaluationIdeal (clusterCoordinates (R := R)) (clusterCoordinates (R := R) 0)=Ideal.span {(7:R)} :=
    cluster_first_ideal
  have h1 : evaluationIdeal (clusterCoordinates (R := R)) (clusterCoordinates (R := R) 7)=⊤ :=
    cluster_second_ideal
  rw [h0,h1] at e
  exact e.trans (LinearEquiv.prodUnique (R := R) (M := R ⧸ Ideal.span {(7:R)}) (M₂ := R ⧸ (⊤ : Ideal R)))

theorem cluster_cokernel_length [IsDomain R] [IsDiscreteValuationRing R] (h7 : (7:R) ≠ 0) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (fullPacket (clusterCoordinates (R := R))).mulVecLin)=
      IsDiscreteValuationRing.addVal R (7:R) := by
  rw [clusterCokernelEquiv.length_eq,quotient_length _ h7]
end ArithCoh.Parshin.PrymMixed
