import RequestProject.Parshin.PicardXLB2.FiniteNormalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
open MvPolynomial
variable {B S : Type*} [CommRing B] [CommRing S]

/-- Universal evaluation out of the actual finite candidate presentation.
This supplies ring homomorphisms, not just polynomial identities at points. -/
def normalizationLift (f : B →+* S) (z q y s : B) (c : Bˣ) (u v : S)
    (hu : u^3=f (z*(c:B)^2)) (hv : v^3=f (q*(↑(c⁻¹):B)^2))
    (hy : u^2=f (y*(c:B))) (hs : u*v=f s) :
    NormalizationAlgebra z q y s c →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom f ![u,v]) (by
    have hi : normalizationIdeal z q y s c ≤ RingHom.ker (eval₂Hom f ![u,v]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      fin_cases i
      · simpa [normalizationRelations] using sub_eq_zero.mpr hu
      · simpa [normalizationRelations] using sub_eq_zero.mpr hv
      · simpa [normalizationRelations] using sub_eq_zero.mpr hy
      · simpa [normalizationRelations] using sub_eq_zero.mpr hs
    exact fun _ h => RingHom.mem_ker.mp (hi h))

lemma normalizationLift_coordinate (f : B →+* S) (z q y s : B) (c : Bˣ) (u v : S)
    (hu : u^3=f (z*(c:B)^2)) (hv : v^3=f (q*(↑(c⁻¹):B)^2))
    (hy : u^2=f (y*(c:B))) (hs : u*v=f s) (i : Fin 2) :
    normalizationLift f z q y s c u v hu hv hy hs (normalizationCoordinate z q y s c i)=
      ![u,v] i := by simp [normalizationLift,normalizationCoordinate]

lemma normalizationLift_base (f : B →+* S) (z q y s : B) (c : Bˣ) (u v : S)
    (hu : u^3=f (z*(c:B)^2)) (hv : v^3=f (q*(↑(c⁻¹):B)^2))
    (hy : u^2=f (y*(c:B))) (hs : u*v=f s) (b : B) :
    normalizationLift f z q y s c u v hu hv hy hs (algebraMap B _ b)=f b := by
  rw [←Ideal.Quotient.mk_algebraMap]
  simp [normalizationLift]

end ArithCoh.Parshin.PicardXLB2
