module

public import RequestProject.Arith.TwoTermQuasiIsoCore
public import RequestProject.Arith.ConeNaturality
public import RequestProject.Arith.ConeTopology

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

/-! Import-owner compatibility only. The cached Core already contains the complete,
byte-identical original declaration body, including TwoTermHomotopyEquiv.isQuasiIso
and TwoTermHomotopyEquiv.symm. Re-export that sole owner rather than redeclaring
its constants. The original public ConeNaturality/ConeTopology imports remain. -/
