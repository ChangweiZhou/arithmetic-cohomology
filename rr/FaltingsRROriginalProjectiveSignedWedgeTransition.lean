import RequestProject.Archimedean.ProjectiveCanonicalSheafNormalization
import RequestProject.Archimedean.ComplexRefinedAmbientTopComparison

/-! SOURCE ONLY / UNCOMPILED. The original projective canonical frame
transition, in its inverse-coordinate orientation. Both chart indices are
retained. This is an application of the existing signed exterior cocycle,
not a change of the original projective orientation. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Geom ArithCoh.Archimedean
open scoped TensorProduct
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The original chart-j signed wedge, expressed in the original chart-i
signed wedge, on their actual common open. -/
theorem originalProjectiveSignedWedge_transition
    (i j : Fin (N+1)) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j) :
    (-1 : Γ(space R N,W)) ^ j.val •
        exteriorPower.ιMulti Γ(space R N,W) N
          (projectiveCoordinateSheafBasis R N j hj) =
      resO (le_inf hi hj)
          ((coordinatePowerCocycle R N (-((N+1 : ℕ) : ℤ))).transition i j) •
        ((-1 : Γ(space R N,W)) ^ i.val •
          exteriorPower.ιMulti Γ(space R N,W) N
            (projectiveCoordinateSheafBasis R N i hi)) := by
  rw [← projectiveSignedExteriorCoordinate_symm_one,
    ← projectiveSignedExteriorCoordinate_symm_one]
  apply (projectiveSignedExteriorCoordinate R N i hi).injective
  rw [projectiveSignedExteriorCoordinate_cocycle R N i j hi hj,
    LinearEquiv.apply_symm_apply, mul_one, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

local macro "originalTop%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.ComplexRefinedAmbientTopComparison
    (`ArithCoh.Archimedean.ComplexRefinedAmbientTopComparison ++ n.getId.eraseMacroScopes))

/-- The same transition through the existing literal semilinear exterior
receiver. No map compatibility is supplied: this is just applying a linear
map to the already proved original cocycle identity. -/
theorem originalProjectiveSignedWedge_transition_map
    (i j : Fin (N+1)) {W : (space R N).Opens}
    (hi : W ≤ standardOpen R N i) (hj : W ≤ standardOpen R N j)
    {S : Type} [CommRing S] (χ : Γ(space R N,W) →+* S)
    (V : ModuleCat S)
    (d : ModuleCat.of Γ(space R N,W) Γ((structureMap R N).kaehler,W) ⟶
      (ModuleCat.restrictScalars χ).obj V) :
    (-1 : S) ^ j.val • exteriorPower.ιMulti S N
        (fun v => d (projectiveCoordinateSheafBasis R N j hj v)) =
      χ (resO (le_inf hi hj)
        ((coordinatePowerCocycle R N (-((N+1 : ℕ) : ℤ))).transition i j)) •
        ((-1 : S) ^ i.val • exteriorPower.ιMulti S N
          (fun v => d (projectiveCoordinateSheafBasis R N i hi v))) := by
  let M := ModuleCat.of Γ(space R N,W) Γ((structureMap R N).kaehler,W)
  let e := exteriorPower.alternatingMapLinearEquiv
    ((originalTop% restrictExteriorAlternating) χ M V d N)
  have hw : ∀ (k : Fin (N+1)) (hk : W ≤ standardOpen R N k),
      e (exteriorPower.ιMulti Γ(space R N,W) N (projectiveCoordinateSheafBasis R N k hk)) =
        exteriorPower.ιMulti S N (fun v => d (projectiveCoordinateSheafBasis R N k hk v)) :=
    fun k hk => (originalTop% restrictExteriorAlternating_lift_wedge) χ M V d N _
  have h := congrArg e (originalProjectiveSignedWedge_transition R N i j hi hj)
  simp only [map_smul] at h
  rw [hw j hj, hw i hi] at h
  have h' : χ ((-1 : Γ(space R N,W)) ^ j.val) • exteriorPower.ιMulti S N
        (fun v => d (projectiveCoordinateSheafBasis R N j hj v)) =
      χ (resO (le_inf hi hj)
        ((coordinatePowerCocycle R N (-((N+1 : ℕ) : ℤ))).transition i j)) •
        (χ ((-1 : Γ(space R N,W)) ^ i.val) • exteriorPower.ιMulti S N
          (fun v => d (projectiveCoordinateSheafBasis R N i hi v))) := h
  simpa only [map_pow, map_neg, map_one] using h'

end ArithCoh.Projective
