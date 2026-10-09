import RequestProject.Parshin.PicardXLB2.FiniteNormalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
variable {B : Type*} [CommRing B]

/-- All four defining equations hold in the actual finite quotient. The
inverse-C cubic for v is equivalent to the source's q=C²v³ relation. -/
theorem normalization_equations (z q y s : B) (c : Bˣ) :
    let f := algebraMap B (NormalizationAlgebra z q y s c)
    let u := normalizationCoordinate z q y s c 0
    let v := normalizationCoordinate z q y s c 1
    f z*(f (c:B))^2=u^3 ∧ f q=(f (c:B))^2*v^3 ∧
      f y*f (c:B)=u^2 ∧ u*v=f s := by
  dsimp
  have he := normalization_cubics z q y s c
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [map_mul,map_pow] using he.1.symm
  · rw [he.2,map_mul,map_pow]
    have hi : algebraMap B (NormalizationAlgebra z q y s c) (c:B)*
        algebraMap B _ (↑(c⁻¹):B)=1 := by rw [←map_mul];simp
    calc
      algebraMap B _ q = algebraMap B _ q*(algebraMap B _ (c:B)*
          algebraMap B _ (↑(c⁻¹):B))^2 := by rw [hi];ring
      _=_ := by ring
  · have h := normalization_relation_zero z q y s c 2
    have hs : normalizationCoordinate z q y s c 0^2=
        algebraMap B (NormalizationAlgebra z q y s c) (y*(c:B)) := by
      apply sub_eq_zero.mp
      simpa [normalizationRelations,normalizationCoordinate] using h
    simpa only [map_mul] using hs.symm
  · have h := normalization_relation_zero z q y s c 3
    apply sub_eq_zero.mp
    simpa [normalizationRelations,normalizationCoordinate] using h

end ArithCoh.Parshin.PicardXLB2
