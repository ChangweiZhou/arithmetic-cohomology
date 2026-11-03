import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# A scheme with two affine charts and affine overlap is quasi-separated

`quasiSeparatedSpace_of_two_affine`: if `X = U ∪ V` with `U`, `V` and `U ∩ V` affine, then `X` is
quasi-separated. This is Mathlib's `Scheme.quasiSeparatedSpace_of_isOpenCover` for the cover
indexed by `Bool`.
-/

open AlgebraicGeometry TopologicalSpace

namespace ArithCoh.Infrastructure

theorem quasiSeparatedSpace_of_two_affine {X : Scheme} (U V : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (hI : IsAffineOpen (U ⊓ V)) :
    QuasiSeparatedSpace X := by
  refine Scheme.quasiSeparatedSpace_of_isOpenCover (fun b : Bool => bif b then U else V) ?_ ?_ ?_
  · show iSup _ = ⊤
    rw [iSup_bool_eq]
    exact hUV
  · intro i
    cases i
    · exact hV
    · exact hU
  · intro i j
    have hI' : IsCompact ((V : Set X) ∩ U) := by
      rw [Set.inter_comm]; exact hI.isCompact
    cases i <;> cases j
    · simpa using hV.isCompact
    · exact hI'
    · exact hI.isCompact
    · simpa using hU.isCompact

end ArithCoh.Infrastructure
