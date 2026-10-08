module
public import RequestProject.Parshin.PrymOneNodeRealization.GlobalProducts
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymOneNodeRealization

variable {k E W : Type*} [Field k] [AddCommGroup E] [Module k E]
  [AddCommGroup W] [Module k W]

/-- An actual right inverse gives kernel-first coordinates for the actual
multiplication map. This is not a definition of the kernel norm as a ratio. -/
def multiplicationSplitEquiv (mu : E →ₗ[k] W) (sectionMap : W →ₗ[k] E)
    (hsection : ∀ w, mu (sectionMap w) = w) : E ≃ₗ[k] (LinearMap.ker mu × W) where
  toFun x := (⟨x - sectionMap (mu x), by simp [hsection]⟩, mu x)
  invFun x := x.1.val + sectionMap x.2
  left_inv x := by simp
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      simp [hsection,x.1.property]
    · simp [hsection,x.1.property]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      simp
      abel
    · simp
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      simp [smul_sub]
    · simp

/-- The target map becomes the genuine projection in kernel-first coordinates. -/
theorem multiplicationSplitEquiv_projection (mu : E →ₗ[k] W)
    (sectionMap : W →ₗ[k] E) (hsection : ∀ w, mu (sectionMap w) = w)
    (x : LinearMap.ker mu × W) :
    mu ((multiplicationSplitEquiv mu sectionMap hsection).symm x) = x.2 := by
  simp [multiplicationSplitEquiv,hsection,x.1.property]

/-- Surjectivity from the six global products supplies actual split coordinates;
local holomorphic/base-change realizations of the frame remain explicit. -/
theorem exists_multiplication_split (mu : E →ₗ[k] W) (hmu : Function.Surjective mu) :
    ∃ sectionMap : W →ₗ[k] E, ∃ split : E ≃ₗ[k] (LinearMap.ker mu × W),
      (∀ w, mu (sectionMap w) = w) ∧ (∀ x, mu (split.symm x) = x.2) := by
  obtain ⟨s,hs⟩ := mu.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hmu)
  have h : ∀ w, mu (s w) = w := fun w => by
    have hw := DFunLike.congr_fun hs w
    simpa using hw
  exact ⟨s,multiplicationSplitEquiv mu s h,h,
    multiplicationSplitEquiv_projection mu s h⟩

/-- Rank 183 belongs to the kernel of the actual surjective multiplication
map, derived from dimensions 189 and 6. -/
theorem actual_multiplication_kernel_rank [FiniteDimensional k E] [FiniteDimensional k W]
    (mu : E →ₗ[k] W) (hmu : Function.Surjective mu)
    (hsource : Module.finrank k E = 189) (htarget : Module.finrank k W = 6) :
    Module.finrank k (LinearMap.ker mu) = 183 := by
  have h := mu.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hmu, finrank_top, hsource, htarget] at h
  omega

/-- A unit selected matrix in an actual target frame proves surjectivity of
an actual multiplication map, over rings as well as fields. -/
theorem realized_selected_matrix_surjective {R E F : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (mu : E →ₗ[R] F) (coords : F ≃ₗ[R] (Fin 6 → R)) (products : Fin 6 → E)
    (A : Matrix (Fin 6) (Fin 6) R) (hA : IsUnit A)
    (hcolumns : ∀ j, coords (mu (products j)) = A.col j) :
    Function.Surjective mu := by
  intro w
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hA (coords w)
  refine ⟨∑ j, z j • products j, coords.injective ?_⟩
  calc
    coords (mu (∑ j, z j • products j)) = A.mulVec z := by
      simp only [map_sum,map_smul,hcolumns]
      ext i
      simp [Matrix.mulVec,dotProduct,Matrix.col,mul_comm]
    _ = coords w := hz

/-- Base-change identification of the actual special-fiber products supplies
its nonzero residue determinant. The lifted full stable-cover map then has
zero actual cokernel length. -/
theorem stable_cover_saturation {R E F : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    (mu : E →ₗ[R] F) (coords : F ≃ₗ[R] (Fin 6 → R)) (products : Fin 6 → E)
    (hspecial : ((Matrix.of fun i j => coords (mu (products j)) i).map
      (IsLocalRing.residue R)).det ≠ 0) :
    Function.Surjective mu ∧ Module.length R (F ⧸ LinearMap.range mu) = 0 := by
  let A : Matrix (Fin 6) (Fin 6) R := Matrix.of fun i j => coords (mu (products j)) i
  have hA := (tame_lifted_minor_surjective A hspecial).1
  have hs := realized_selected_matrix_surjective mu coords products A hA (fun _ => rfl)
  exact ⟨hs,cokernel_length_zero mu hs⟩

end ArithCoh.Parshin.PrymOneNodeRealization
