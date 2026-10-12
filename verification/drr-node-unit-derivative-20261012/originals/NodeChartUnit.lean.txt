module

public import RequestProject.Mumford.NodeCotangentDefect
public import RequestProject.Mumford.SemistableBookkeeping

/-!
# Normalized transition and cocycle for the actual node cotangent cokernel

The ORIGINAL map nodeCanonicalMap R π for A=R[x,y]/(xy-π) has
cokernel canonically identified by the existing nodeDefectEquiv and
nodeResidueEquiv with R/(π). These results use arbitrary commutative
R, including local DVR units not arising from global O_K units.

We derive a normalized cokernel comparison when parameter ideals agree
and prove its strict triple-overlap cocycle on actual quotient classes.
The separate original sheaf-coordinate transport on Ω and ω is still
open; this is local algebra, not the full global Mumford comparison.
-/

@[expose] public section
noncomputable section

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Mumford

namespace ArithCoh.Mumford.NodeChartUnit

variable {R : Type*} [CommRing R]

/-- Normalize the cokernel of the original cotangent-to-dualizing map
using the project's existing conormal and residue equivalences. -/
def cokernelNormalized (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) :
    (NodeOmega R π ⧸ LinearMap.range (nodeCanonicalMap R π)) ≃ₗ[R]
      (R ⧸ Ideal.span {π}) :=
  ((nodeDefectEquiv (R := R) (π := π) hπ).restrictScalars R).trans
    (nodeResidueEquiv R π).toLinearEquiv

/-- The quotient equivalence fixes each literal quotient class [a]. -/
theorem residueQuotientEq_mk {I J : Ideal R} (h : I = J) (a : R) :
    (Ideal.quotientEquivAlgOfEq R h) (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk J a :=
  Ideal.quotientEquivAlgOfEq_mk R h a

/-- Actual strict cocycle of these quotient-identity maps. -/
theorem residueQuotientEq_cocycle {I J H : Ideal R}
    (hIJ : I = J) (hJH : J = H) :
    (Ideal.quotientEquivAlgOfEq R hIJ).trans
      (Ideal.quotientEquivAlgOfEq R hJH) =
        Ideal.quotientEquivAlgOfEq R (hIJ.trans hJH) := by
  ext z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [AlgEquiv.trans_apply, residueQuotientEq_mk]

/-- Genuine comparison of the original node cotangent cokernel modules,
constructed from the already-proved normalization and quotient identity. -/
def cokernelEq (π ρ : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (hρ : ∀ r : R, ρ * r = 0 → r = 0)
    (h : Ideal.span {π} = Ideal.span {ρ}) :
    (NodeOmega R π ⧸ LinearMap.range (nodeCanonicalMap R π)) ≃ₗ[R]
      (NodeOmega R ρ ⧸ LinearMap.range (nodeCanonicalMap R ρ)) :=
  ((cokernelNormalized π hπ).trans
    (Ideal.quotientEquivAlgOfEq R h).toLinearEquiv).trans
    (cokernelNormalized ρ hρ).symm

/-- The actual cokernel comparison preserves the normalized residue. -/
theorem cokernelEq_residue (π ρ : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (hρ : ∀ r : R, ρ * r = 0 → r = 0)
    (h : Ideal.span {π} = Ideal.span {ρ})
    (z : NodeOmega R π ⧸ LinearMap.range (nodeCanonicalMap R π)) :
    cokernelNormalized ρ hρ (cokernelEq π ρ hπ hρ h z) =
      (Ideal.quotientEquivAlgOfEq R h).toLinearEquiv
        (cokernelNormalized π hπ z) := by
  simp only [cokernelEq, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- Actual strict cocycle on the node cotangent cokernel modules.
No independent cocycle or Mumford input is postulated. -/
theorem cokernelEq_cocycle (π ρ σ : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0)
    (hρ : ∀ r : R, ρ * r = 0 → r = 0)
    (hσ : ∀ r : R, σ * r = 0 → r = 0)
    (h₁ : Ideal.span {π} = Ideal.span {ρ})
    (h₂ : Ideal.span {ρ} = Ideal.span {σ}) :
    (cokernelEq π ρ hπ hρ h₁).trans (cokernelEq ρ σ hρ hσ h₂) =
      cokernelEq π σ hπ hσ (h₁.trans h₂) := by
  apply LinearEquiv.ext
  intro z
  apply (cokernelNormalized σ hσ).injective
  calc
    cokernelNormalized σ hσ
        ((cokernelEq π ρ hπ hρ h₁).trans (cokernelEq ρ σ hρ hσ h₂) z) =
        (Ideal.quotientEquivAlgOfEq R h₂).toLinearEquiv
          (cokernelNormalized ρ hρ (cokernelEq π ρ hπ hρ h₁ z)) := by
            simp only [LinearEquiv.trans_apply, cokernelEq_residue]
    _ = (Ideal.quotientEquivAlgOfEq R h₂).toLinearEquiv
          ((Ideal.quotientEquivAlgOfEq R h₁).toLinearEquiv
            (cokernelNormalized π hπ z)) := by rw [cokernelEq_residue]
    _ = (Ideal.quotientEquivAlgOfEq R (h₁.trans h₂)).toLinearEquiv
          (cokernelNormalized π hπ z) := by
            have h := residueQuotientEq_cocycle (R := R) h₁ h₂
            exact congrArg (fun (f : (R ⧸ Ideal.span {π}) ≃ₐ[R]
              (R ⧸ Ideal.span {σ})) => f (cokernelNormalized π hπ z)) h
    _ = cokernelNormalized σ hσ (cokernelEq π σ hπ hσ (h₁.trans h₂) z) :=
      (cokernelEq_residue π σ hπ hσ (h₁.trans h₂) z).symm

/-- This holds for ALL local units, not only O_K-global units. -/
theorem unitParameterIdeal (π : R) (u : Rˣ) :
    Ideal.span {(u : R) * π} = Ideal.span {π} :=
  Ideal.span_singleton_mul_left_unit (Units.isUnit u) π

theorem unitParameter_nzd (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) (u : Rˣ) :
    ∀ r : R, ((u : R) * π) * r = 0 → r = 0 := by
  intro r hr
  apply hπ r
  calc
    π * r = ((u⁻¹ : Rˣ) : R) * (((u : R) * π) * r) := by
      simp [mul_assoc]
    _ = 0 := by rw [hr, mul_zero]

/-- Local-unit transition of the actual node cokernel. -/
def cokernelUnitChange (π : R)
    (hπ : ∀ r : R, π * r = 0 → r = 0) (u : Rˣ) :
    (NodeOmega R ((u : R) * π) ⧸
      LinearMap.range (nodeCanonicalMap R ((u : R) * π))) ≃ₗ[R]
    (NodeOmega R π ⧸ LinearMap.range (nodeCanonicalMap R π)) :=
  cokernelEq ((u : R) * π) π (unitParameter_nzd π hπ u) hπ
    (unitParameterIdeal π u)

/-- ORIGINAL polynomial change of nodal coordinates x'↦u^e x,y'↦y. -/
def unitChartPolynomial (u : Rˣ) (e : ℕ) :
    NodeAmbient R →ₐ[R] NodeAmbient R :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i = 0 then MvPolynomial.C ((u : R) ^ e) * MvPolynomial.X (0 : Fin 2)
    else MvPolynomial.X (1 : Fin 2))

/-- New equation maps to a UNIT times the original equation. -/
theorem unitChartPolynomial_nodeEquation (u : Rˣ) (t : R) (e : ℕ) :
    unitChartPolynomial u e (nodeEquation R (((u : R) * t) ^ e)) =
      MvPolynomial.C ((u : R) ^ e) * nodeEquation R (t ^ e) := by
  simp [unitChartPolynomial, nodeEquation, mul_pow]
  ring

/-- The coordinate change descends to the actual nodal coordinate ring. -/
def unitChartNodeAlgHom (u : Rˣ) (t : R) (e : ℕ) :
    NodeRing R (((u : R) * t) ^ e) →ₐ[R] NodeRing R (t ^ e) :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ R (Ideal.span {nodeEquation R (t ^ e)})).comp
      (unitChartPolynomial u e)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul]
    have heq :
        ((Ideal.Quotient.mkₐ R (Ideal.span {nodeEquation R (t ^ e)})).comp
          (unitChartPolynomial u e))
            (nodeEquation R (((u : R) * t) ^ e)) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {nodeEquation R (t ^ e)})
        (unitChartPolynomial u e (nodeEquation R (((u : R) * t) ^ e))) = 0
      rw [unitChartPolynomial_nodeEquation]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    rw [heq, mul_zero])

theorem unitChartNodeAlgHom_x (u : Rˣ) (t : R) (e : ℕ) :
    unitChartNodeAlgHom u t e (nodeX R (((u : R) * t) ^ e)) =
      algebraMap R (NodeRing R (t ^ e)) ((u : R) ^ e) * nodeX R (t ^ e) := by
  simp [unitChartNodeAlgHom, nodeX, unitChartPolynomial, algebraMap_nodeRing]

theorem unitChartNodeAlgHom_y (u : Rˣ) (t : R) (e : ℕ) :
    unitChartNodeAlgHom u t e (nodeY R (((u : R) * t) ^ e)) =
      nodeY R (t ^ e) := by
  simp [unitChartNodeAlgHom, nodeY, unitChartPolynomial]

/-- The ORIGINAL Ω→ω coefficient map also obeys the unit chart law. -/
theorem nodeCotangentMap_unit_covariance (u : Rˣ) (e : ℕ)
    (x y : R) (p : R × R) :
    ArithCoh.nodeCotangentMap (((u : R) ^ e) * x) y p =
      ArithCoh.nodeCotangentMap x y
        (((u : R) ^ e * p.1), p.2) := by
  rw [ArithCoh.nodeCotangentMap_apply, ArithCoh.nodeCotangentMap_apply]
  ring

/-- Original thick-node ideal equality under any LOCAL base unit. -/
theorem unitThickIdeal (t : R) (e : ℕ) (u : Rˣ) :
    Ideal.span {((u : R) * t) ^ e} = Ideal.span {t ^ e} := by
  rw [mul_pow]
  simpa using (unitParameterIdeal (t ^ e) (u ^ e))

end ArithCoh.Mumford.NodeChartUnit
