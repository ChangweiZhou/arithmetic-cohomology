import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
import RequestProject.Geometry.MayerVietorisBridge
import Mathlib.Topology.Sheaves.MayerVietoris
import RequestProject.Curves.FiniteAffineCover
import RequestProject.BaseLinear.SchemeActionCore

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Actual higher cohomology on a two-affine union

This is a geometric sublemma, not the general arithmetic-curve amplitude theorem.
The affine cover is an explicit hypothesis here. Nothing asserts that fibre
dimension one by itself furnishes such a cover of the total arithmetic surface.
Every vanishing below is for the actual derived-functor sheaf cohomology `H'`.
-/

section
noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ProjectiveFiniteness

namespace ArithCoh.SerreLambda

section AbelianSheaves

variable {X : TopCat.{u}}
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U V : Opens X)

/-- The exact Mayer–Vietoris segment, in arbitrary adjacent degrees, kills
the union term when its two neighbours vanish. -/
theorem Hsucc_union_subsingleton (q : ℕ)
    (hUV : Subsingleton (F.H' q (U ⊓ V)))
    (hU : Subsingleton (F.H' (q + 1) U))
    (hV : Subsingleton (F.H' (q + 1) V)) :
    Subsingleton (F.H' (q + 1) (U ⊔ V)) := by
  let S := Opens.mayerVietorisSquare U V
  have hex := (S.sequence_exact F q (q + 1) rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at hex
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := hex x
    (@Subsingleton.elim _ (ArithCoh.MayerVietorisBridge.subsingleton_biprod hU hV) _ _)
  have hy0 : y = 0 := Subsingleton.elim (h := hUV) _ _
  rw [← hy, hy0, map_zero]

end AbelianSheaves

section Schemes

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
  {U V : X.Opens}

/-- Actual quasicoherent sheaf cohomology on a union of two affine opens,
with affine intersection, is zero in every degree at least two. -/
theorem twoAffine_Hq_subsingleton (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : IsAffineOpen (U ⊓ V)) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((modAb F).H' q (U ⊔ V)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact Hsucc_union_subsingleton (modAb F) U V m
    (affine_Hq_subsingleton_of_isQuasicoherent F hUV m (by omega))
    (affine_Hq_subsingleton_of_isQuasicoherent F hU (m + 1) (by omega))
    (affine_Hq_subsingleton_of_isQuasicoherent F hV (m + 1) (by omega))

/-- Separatedness supplies the affine intersection; the two-affine cover
itself remains visible as a genuine geometric hypothesis. -/
theorem twoAffineCover_Hq_subsingleton [X.IsSeparated]
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcov : U ⊔ V = ⊤)
    (q : ℕ) (hq : 2 ≤ q) : Subsingleton ((modAb F).H' q ⊤) := by
  rw [← hcov]
  exact twoAffine_Hq_subsingleton F hU hV
    (isAffineOpen_inf_of_isSeparated hU hV) q hq

/-- The same statement uses the existing canonical base-ring action. -/
theorem twoAffineCover_HR_subsingleton [X.IsSeparated]
    {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤))
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hcov : U ⊔ V = ⊤)
    (q : ℕ) (hq : 2 ≤ q) : Subsingleton (HR φ F q) :=
  twoAffineCover_Hq_subsingleton F hU hV hcov q hq

end Schemes

end ArithCoh.SerreLambda
