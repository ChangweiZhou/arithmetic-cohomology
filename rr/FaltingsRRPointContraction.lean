import FaltingsRRPointContractionBasic
import Lean.Util.CollectAxioms

set_option stderrAsMessages false
noncomputable section
open scoped BigOperators
open ArithCoh.SerreLambda ArithCoh.SerreLambda.ExtEquationChange
namespace ArithCoh.Faltings.RRPointLaurent
variable {R : Type} [CommRing R] {N : ℕ}

/-- Exact bridge from the original left contraction to the same point
cochain pairing. No determinant sign is introduced at this bridge. -/
theorem pointPairing_contraction (j : ℕ)
    (d : Module.Dual R (Fin N → R))
    (m : Fin j → Module.Dual R (Fin N → R))
    (x : ⋀[R]^(j+1) (Fin N → R)) :
    exteriorPower.pairingDual R (Fin N → R) j (exteriorPower.ιMulti R j m)
      (exteriorContraction j d x) =
    exteriorPower.pairingDual R (Fin N → R) (j+1)
      (exteriorPower.ιMulti R (j+1) (Fin.cons d m)) x := by
  have h : (exteriorPower.pairingDual R (Fin N → R) j
      (exteriorPower.ιMulti R j m)).comp (exteriorContraction j d) =
      exteriorPower.pairingDual R (Fin N → R) (j+1)
        (exteriorPower.ιMulti R (j+1) (Fin.cons d m)) := by
    apply exteriorPower.linearMap_ext
    ext v
    have hc : exteriorContraction j d (exteriorPower.ιMulti R (j+1) v) =
        ∑ i : Fin (j+1), (-1 : R)^i.val •
          (d (v i) • exteriorPower.ιMulti R j (i.removeNth v)) := by
      apply Subtype.ext
      simpa only [exteriorContraction_coe, exteriorPower.ιMulti_apply_coe,
        Submodule.coe_sum, Submodule.coe_smul] using pointContract_multivector d j v
    change exteriorPower.pairingDual R (Fin N → R) j
      (exteriorPower.ιMulti R j m)
        (exteriorContraction j d (exteriorPower.ιMulti R (j+1) v)) = _
    rw [hc]
    exact pointPairing_laplace j d m v
  exact LinearMap.congr_fun h x

/-- The finite cochain horizontal term is the ORIGINAL recursive equation
boundary, through its already normalized adapter, with coefficient +1. -/
theorem pointPairing_equationDifferential (F : Fin N → R) (j : ℕ)
    (m : Fin j → Module.Dual R (Fin N → R))
    (x : EquationTerm R N (j+1)) :
    exteriorPower.pairingDual R (Fin N → R) j (exteriorPower.ιMulti R j m)
      (equationExteriorEquiv R N j (equationDifferential F j x)) =
    exteriorPower.pairingDual R (Fin N → R) (j+1)
      (exteriorPower.ιMulti R (j+1) (Fin.cons (equationFunctional F) m))
        (equationExteriorEquiv R N (j+1) x) := by
  have hc : equationExteriorEquiv R N j (equationDifferential F j x) =
      exteriorContraction j (equationFunctional F)
        (equationExteriorEquiv R N (j+1) x) := by
    apply Subtype.ext
    exact equationExteriorEquiv_differential F j x
  rw [hc]
  exact pointPairing_contraction j (equationFunctional F) m _
end ArithCoh.Faltings.RRPointLaurent

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRPointLaurent.pointPairing_contraction,
      ``ArithCoh.Faltings.RRPointLaurent.pointPairing_equationDifferential] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
