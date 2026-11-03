module
public import RequestProject.Mumford.NodeIntrinsicUnitAdjunction

/-!
# Strict composition for two ORIGINAL local-unit nodal changes

The actual coordinate maps x -> u^e*x and then x -> v^e*x
compose to (v*u)^e*x. Because the parameter expressions are not
syntactically identical, the comparison uses the canonical equality-of-
parameter quotient algebra equivalence, not an informal coercion.
The result is carried through the genuine conormal/Alt2 tensor transport,
its evaluation-dual on NodeOmega, and the actual Ω -> ω canonical map.

Source candidate: focused Lean typechecking remains necessary.
-/
@[expose] public section
noncomputable section
open ArithCoh.Mumford
namespace ArithCoh.Mumford.NodeTwoUnitComposition
open NodeChartUnit NodeChartKaehlerPullback NodeIntrinsicUnitAdjunction
open scoped TensorProduct
variable {R : Type*} [CommRing R]

abbrev middle (u : Rˣ) (t : R) (e : ℕ) : R := ((u : R) * t) ^ e
abbrev start (u v : Rˣ) (t : R) (e : ℕ) : R :=
  ((v : R) * ((u : R) * t)) ^ e
abbrev target (t : R) (e : ℕ) : R := t ^ e
abbrev F (u : Rˣ) (t : R) (e : ℕ) := unitChartNodeAlgHom u t e

/-- Strict base-ring equality behind the two-step source identification. -/
theorem start_eq_direct (u v : Rˣ) (t : R) (e : ℕ) :
    start u v t e = (((v * u : Rˣ) : R) * t) ^ e := by
  apply congrArg (fun a : R => a ^ e)
  simp only [Units.val_mul]
  ring

/-- Canonical quotient equivalence induced by equality of the ACTUAL
hypersurface equations, fixing every polynomial residue class. -/
def sourceAssoc (u v : Rˣ) (t : R) (e : ℕ) :
    NodeRing R (start u v t e) ≃ₐ[R]
      NodeRing R ((((v * u : Rˣ) : R) * t) ^ e) :=
  Ideal.quotientEquivAlgOfEq R (by
    change Ideal.span {nodeEquation R (start u v t e)} =
      Ideal.span {nodeEquation R ((((v * u : Rˣ) : R) * t) ^ e)}
    rw [start_eq_direct u v t e])

@[simp] theorem sourceAssoc_mk (u v : Rˣ) (t : R) (e : ℕ)
    (p : NodeAmbient R) :
    sourceAssoc u v t e (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ p := by
  exact Ideal.quotientEquivAlgOfEq_mk R _ p

/-- The actual two-step coordinate change multiplies x by (v*u)^e. -/
theorem composed_x (u v : Rˣ) (t : R) (e : ℕ) :
    F u t e (F v ((u : R) * t) e (nodeX R (start u v t e))) =
      algebraMap R (NodeRing R (target t e)) (((v * u : Rˣ) : R) ^ e) *
        nodeX R (target t e) := by
  rw [unitChartNodeAlgHom_x, map_mul, unitChartNodeAlgHom_x]
  rw [show F u t e (algebraMap R (NodeRing R (middle u t e)) ((v : R) ^ e)) =
      algebraMap R (NodeRing R (target t e)) ((v : R) ^ e) from
        (F u t e).commutes ((v : R) ^ e)]
  rw [← mul_assoc, ← map_mul, ← mul_pow, Units.val_mul]

/-- The actual two-step coordinate change preserves y. -/
theorem composed_y (u v : Rˣ) (t : R) (e : ℕ) :
    F u t e (F v ((u : R) * t) e (nodeY R (start u v t e))) =
      nodeY R (target t e) := by
  rw [unitChartNodeAlgHom_y, unitChartNodeAlgHom_y]

/-- Strict ring-map coherence on the original nodal coordinate algebra,
not merely equality of generator coefficients or Picard classes. -/
theorem composed_ring (u v : Rˣ) (t : R) (e : ℕ) :
    (F u t e).comp (F v ((u : R) * t) e) =
      (F (v * u) t e).comp (sourceAssoc u v t e).toAlgHom := by
  let q : NodeAmbient R →ₐ[R] NodeRing R (start u v t e) :=
    Ideal.Quotient.mkₐ R (Ideal.span {nodeEquation R (start u v t e)})
  have hpre : ((F u t e).comp (F v ((u : R) * t) e)).comp q =
      ((F (v * u) t e).comp (sourceAssoc u v t e).toAlgHom).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change F u t e (F v ((u : R) * t) e (nodeX R (start u v t e))) =
          F (v * u) t e (sourceAssoc u v t e (nodeX R (start u v t e)))
      have hs : sourceAssoc u v t e (nodeX R (start u v t e)) =
          nodeX R ((((v * u : Rˣ) : R) * t) ^ e) := by
        simpa only [nodeX] using sourceAssoc_mk u v t e (MvPolynomial.X 0)
      rw [hs]
      conv_rhs => rw [unitChartNodeAlgHom_x]
      exact composed_x u v t e
    · change F u t e (F v ((u : R) * t) e (nodeY R (start u v t e))) =
          F (v * u) t e (sourceAssoc u v t e (nodeY R (start u v t e)))
      have hs : sourceAssoc u v t e (nodeY R (start u v t e)) =
          nodeY R ((((v * u : Rˣ) : R) * t) ^ e) := by
        simpa only [nodeY] using sourceAssoc_mk u v t e (MvPolynomial.X 1)
      rw [hs]
      conv_rhs => rw [unitChartNodeAlgHom_y]
      exact composed_y u v t e
  apply AlgHom.ext
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun hpre p

abbrev Adj (p : R) :=
  nodeConormal R p ⊗[NodeRing R p]
    Alt2 (NodeRing R p) (NodeForms R p)

/-- Composition in the original adjunction tensor line: the frame
carries exactly the composite original algebra map. -/
theorem composed_tensor_frame (u v : Rˣ) (t : R) (e : ℕ)
    (hStart : ∀ r : R, start u v t e * r = 0 → r = 0)
    (hMiddle : ∀ r : R, middle u t e * r = 0 → r = 0)
    (hTarget : ∀ r : R, target t e * r = 0 → r = 0)
    (z : Adj (start u v t e)) :
    tensorFrame hTarget
      (tensorUnit u t e hMiddle hTarget
        (tensorUnit v ((u : R) * t) e hStart hMiddle z)) =
      (F u t e) ((F v ((u : R) * t) e) (tensorFrame hStart z)) := by
  rw [tensorUnit_frame, tensorUnit_frame]

/-- Full dual-evaluation composition law on the ORIGINAL conormal
tensor and NodeOmega, using the existing intrinsic unit theorem twice. -/
theorem composed_omega_evaluation (u v : Rˣ) (t : R) (e : ℕ)
    (hStart : ∀ r : R, start u v t e * r = 0 → r = 0)
    (hMiddle : ∀ r : R, middle u t e * r = 0 → r = 0)
    (hTarget : ∀ r : R, target t e * r = 0 → r = 0)
    (φ : NodeOmega R (start u v t e)) (z : Adj (start u v t e)) :
    (omegaFramePullback u t e hMiddle hTarget
        (omegaFramePullback v ((u : R) * t) e hStart hMiddle φ))
      (tensorUnit u t e hMiddle hTarget
        (tensorUnit v ((u : R) * t) e hStart hMiddle z)) =
      (F u t e) ((F v ((u : R) * t) e) (φ z)) := by
  calc
    _ = (F u t e)
          ((omegaFramePullback v ((u : R) * t) e hStart hMiddle φ)
            (tensorUnit v ((u : R) * t) e hStart hMiddle z)) :=
            omegaFramePullback_dual_evaluation u t e hMiddle hTarget _ _
    _ = (F u t e) ((F v ((u : R) * t) e) (φ z)) := by
      rw [omegaFramePullback_dual_evaluation]

/-- Original Ω→ω canonical map respects two successive unit changes. -/
theorem composed_canonicalMap (u v : Rˣ) (t : R) (e : ℕ)
    (hStart : ∀ r : R, start u v t e * r = 0 → r = 0)
    (hMiddle : ∀ r : R, middle u t e * r = 0 → r = 0)
    (hTarget : ∀ r : R, target t e * r = 0 → r = 0)
    (η : Ω[NodeRing R (start u v t e)⁄R]) :
    omegaFramePullback u t e hMiddle hTarget
      (omegaFramePullback v ((u : R) * t) e hStart hMiddle
        (nodeCanonicalMap R (start u v t e) η)) =
      nodeCanonicalMap R (target t e)
        (kaehlerUnitPullback u t e
          (kaehlerUnitPullback v ((u : R) * t) e η)) := by
  rw [nodeCanonicalMap_unit_naturality v ((u : R) * t) e hStart hMiddle,
      nodeCanonicalMap_unit_naturality u t e hMiddle hTarget]

end ArithCoh.Mumford.NodeTwoUnitComposition
