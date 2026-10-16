module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma1

/-!
# Arithmetic Riemann–Roch, Lemma 2: right-hand-side expansions

The paper's right-hand side `½(D, D−ω)` changes under `D ↦ D+e` by
`½((D+e, D+e−ω) − (D, D−ω))`. We expand this by bilinearity (`rhs_change_eq`),
then specialize: for a section it equals `(D−ω, s)` via adjunction; for a
fibre component it equals `½(C, 2D+C−ω)`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- General bilinear expansion of the RHS change. -/
public theorem rhs_change_eq (R : RRData D) (d e : D) :
    1 / 2 * (R.ipair (d + e) (d + e - R.omega) - R.ipair d (d - R.omega))
      = R.ipair d e + 1 / 2 * R.ipair e e - 1 / 2 * R.ipair e R.omega := by
  rw [ipair_sub_right R.toArakelovData (d + e) (d + e) R.omega,
    ipair_sub_right R.toArakelovData d d R.omega,
    R.toArakelovData.ipair_add_left d e (d + e),
    R.toArakelovData.ipair_add_left d e R.omega,
    R.toArakelovData.ipair_add_right d d e,
    R.toArakelovData.ipair_add_right e d e,
    R.toArakelovData.ipair_symm e d]
  ring

/-- Section move: the RHS change equals `(D−ω, s)` (paper §4). -/
public theorem rhs_change_section (R : RRData D) (S : SectionMoveData R)
    (d : D) :
    1 / 2 * (R.ipair (d + S.sect) (d + S.sect - R.omega)
        - R.ipair d (d - R.omega))
      = R.ipair (d - R.omega) S.sect := by
  rw [rhs_change_eq R d S.sect,
    ipair_sub_left R.toArakelovData d R.omega S.sect,
    S.adjunction, R.toArakelovData.ipair_symm S.sect R.omega]
  ring

/-- Fibre-component move: the RHS change equals `½(C, 2D+C−ω)`. -/
public theorem rhs_change_comp (R : RRData D) (C : FibreComponentData R)
    (d : D) :
    1 / 2 * (R.ipair (d + C.comp) (d + C.comp - R.omega)
        - R.ipair d (d - R.omega))
      = 1 / 2 * R.ipair C.comp (d + d + C.comp - R.omega) := by
  rw [rhs_change_eq R d C.comp]
  have hexpand : R.ipair C.comp (d + d + C.comp - R.omega)
      = 2 * R.ipair C.comp d + R.ipair C.comp C.comp
        - R.ipair C.comp R.omega := by
    rw [ipair_sub_right R.toArakelovData C.comp (d + d + C.comp) R.omega,
      R.toArakelovData.ipair_add_right C.comp (d + d) C.comp,
      R.toArakelovData.ipair_add_right C.comp d d]
    ring
  rw [hexpand, R.toArakelovData.ipair_symm C.comp d]
  ring

end ArithCoh.Faltings.Calculus
