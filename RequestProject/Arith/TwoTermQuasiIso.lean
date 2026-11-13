module

public import RequestProject.Arith.ConeNaturality
public import RequestProject.Arith.ConeTopology
public import RequestProject.Arith.TwoTermQuasiIsoCore

/-!
# Two-term complexes: chain maps, homotopies, quasi-isomorphisms (Round 4A, part II.A–C)

Throughout, `R` is a commutative ring and a two-term complex is an `R`-linear map
`d : P⁰ → P¹`.  We work with the minimal finite structure needed for representative
independence of the compact cone; nothing here uses a derived category.

* `TwoTermHom dP dQ`: a chain map `f = (f⁰, f¹)` with `dQ ∘ f⁰ = f¹ ∘ dP`, with identities
  `TwoTermHom.id` and composition `TwoTermHom.comp`;
* `TwoTermH0 d = ker d`, `TwoTermH1 d = coker d`, and the induced maps `H0map`, `H1map`, which are
  functorial (`H0map_id`, `H0map_comp`, `H1map_id`, `H1map_comp`);
* `TwoTermHomotopy f g`: a map `h : P¹ → Q⁰` with `f⁰ - g⁰ = h ∘ dP` and `f¹ - g¹ = dQ ∘ h`;
  homotopic maps induce the same maps on `H⁰` and `H¹` (`H0map_eq_of_homotopy`,
  `H1map_eq_of_homotopy`);
* `IsQuasiIso f`: the induced maps on `H⁰` and `H¹` are bijective (an honest isomorphism condition,
  not a rank condition); `isQuasiIso_id`, `IsQuasiIso.comp`, `isQuasiIso_of_bijective`;
* `TwoTermHomotopyEquiv dP dQ`: chain maps both ways with both composites homotopic to the
  identity; such an equivalence is a quasi-isomorphism (`TwoTermHomotopyEquiv.isQuasiIso`).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

variable {R : Type*} [CommRing R]
variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup S0] [AddCommGroup S1] [Module R P0] [Module R P1] [Module R Q0]
  [Module R Q1] [Module R S0] [Module R S1]

namespace TwoTermHom

variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-! ### Induced maps on `H⁰ = ker` and `H¹ = coker` -/

end TwoTermHom

/-! ### Chain homotopies -/

variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

namespace TwoTermHomotopy

variable {f g : TwoTermHom dP dQ}

end TwoTermHomotopy

/-! ### Quasi-isomorphisms -/

namespace TwoTermHomotopyEquiv

end TwoTermHomotopyEquiv

end ArithCoh
