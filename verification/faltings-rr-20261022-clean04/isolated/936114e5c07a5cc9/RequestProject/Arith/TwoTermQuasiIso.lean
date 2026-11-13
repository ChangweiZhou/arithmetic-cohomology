module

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

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

variable {R : Type*} [CommRing R]
variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup S0] [AddCommGroup S1] [Module R P0] [Module R P1] [Module R Q0]
  [Module R Q1] [Module R S0] [Module R S1]

/-- A **chain map** of two-term complexes `[P⁰ --dP--> P¹] → [Q⁰ --dQ--> Q¹]`. -/
structure TwoTermHom (dP : P0 →ₗ[R] P1) (dQ : Q0 →ₗ[R] Q1) where
  /-- The degree-0 component. -/
  f0 : P0 →ₗ[R] Q0
  /-- The degree-1 component. -/
  f1 : P1 →ₗ[R] Q1
  /-- The chain-map identity `dQ ∘ f⁰ = f¹ ∘ dP`. -/
  comm : dQ ∘ₗ f0 = f1 ∘ₗ dP

/-- `H⁰` of a two-term complex: `ker d`. -/
abbrev TwoTermH0 (d : P0 →ₗ[R] P1) : Submodule R P0 := LinearMap.ker d

/-- `H¹` of a two-term complex: `coker d`. -/
abbrev TwoTermH1 (d : P0 →ₗ[R] P1) : Type _ := P1 ⧸ LinearMap.range d

namespace TwoTermHom

variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

lemma comm_apply (f : TwoTermHom dP dQ) (p : P0) : dQ (f.f0 p) = f.f1 (dP p) :=
  congrArg (fun g => g p) f.comm

@[ext] lemma ext' {f g : TwoTermHom dP dQ} (h0 : f.f0 = g.f0) (h1 : f.f1 = g.f1) : f = g := by
  cases f; cases g; cases h0; cases h1; rfl

variable (dP) in
/-- The identity chain map. -/
def id : TwoTermHom dP dP where
  f0 := LinearMap.id
  f1 := LinearMap.id
  comm := by rw [LinearMap.comp_id, LinearMap.id_comp]

/-- Composition of chain maps, `g ∘ f`. -/
def comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) : TwoTermHom dP dS where
  f0 := g.f0 ∘ₗ f.f0
  f1 := g.f1 ∘ₗ f.f1
  comm := by
    rw [← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc]

@[simp] lemma id_f0 : (id dP).f0 = LinearMap.id := rfl
@[simp] lemma id_f1 : (id dP).f1 = LinearMap.id := rfl
@[simp] lemma comp_f0 (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).f0 = g.f0 ∘ₗ f.f0 := rfl
@[simp] lemma comp_f1 (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).f1 = g.f1 ∘ₗ f.f1 := rfl

/-! ### Induced maps on `H⁰ = ker` and `H¹ = coker` -/

/-- The induced map `H⁰(P) = ker dP → ker dQ = H⁰(Q)`. -/
def H0map (f : TwoTermHom dP dQ) : TwoTermH0 dP →ₗ[R] TwoTermH0 dQ :=
  f.f0.restrict (fun p hp => by
    rw [LinearMap.mem_ker] at hp ⊢
    rw [f.comm_apply, hp, map_zero])

/-- The induced map `H¹(P) = coker dP → coker dQ = H¹(Q)`. -/
def H1map (f : TwoTermHom dP dQ) : TwoTermH1 dP →ₗ[R] TwoTermH1 dQ :=
  Submodule.mapQ _ _ f.f1 (by
    rintro _ ⟨p, rfl⟩
    exact ⟨f.f0 p, f.comm_apply p⟩)

@[simp] lemma H0map_coe (f : TwoTermHom dP dQ) (x : TwoTermH0 dP) :
    (f.H0map x : Q0) = f.f0 x := rfl

@[simp] lemma H1map_mk (f : TwoTermHom dP dQ) (q : P1) :
    f.H1map (Submodule.Quotient.mk q) = Submodule.Quotient.mk (f.f1 q) := rfl

variable (dP) in
theorem H0map_id : (id dP).H0map = LinearMap.id := by
  ext x; rfl

theorem H0map_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).H0map = g.H0map ∘ₗ f.H0map := by
  ext x; rfl

variable (dP) in
theorem H1map_id : (id dP).H1map = LinearMap.id := by
  ext q; rfl

theorem H1map_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).H1map = g.H1map ∘ₗ f.H1map := by
  ext q; rfl

end TwoTermHom

/-! ### Chain homotopies -/

variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-- A **chain homotopy** between chain maps `f, g : P → Q` of two-term complexes: a map
`h : P¹ → Q⁰` with `f⁰ - g⁰ = h ∘ dP` and `f¹ - g¹ = dQ ∘ h`. -/
structure TwoTermHomotopy (f g : TwoTermHom dP dQ) where
  /-- The homotopy `h : P¹ → Q⁰`. -/
  h : P1 →ₗ[R] Q0
  /-- Degree 0: `f⁰ - g⁰ = h ∘ dP`. -/
  h0 : f.f0 - g.f0 = h ∘ₗ dP
  /-- Degree 1: `f¹ - g¹ = dQ ∘ h`. -/
  h1 : f.f1 - g.f1 = dQ ∘ₗ h

namespace TwoTermHomotopy

variable {f g : TwoTermHom dP dQ}

lemma h0_apply (H : TwoTermHomotopy f g) (p : P0) : f.f0 p - g.f0 p = H.h (dP p) :=
  congrArg (fun k => k p) H.h0

lemma h1_apply (H : TwoTermHomotopy f g) (q : P1) : f.f1 q - g.f1 q = dQ (H.h q) :=
  congrArg (fun k => k q) H.h1

/-- The zero homotopy `f ≃ f`. -/
def refl (f : TwoTermHom dP dQ) : TwoTermHomotopy f f where
  h := 0
  h0 := by rw [sub_self, LinearMap.zero_comp]
  h1 := by rw [sub_self, LinearMap.comp_zero]

/-- Homotopies can be reversed. -/
def symm (H : TwoTermHomotopy f g) : TwoTermHomotopy g f where
  h := -H.h
  h0 := by rw [← neg_sub, H.h0, LinearMap.neg_comp]
  h1 := by rw [← neg_sub, H.h1, LinearMap.comp_neg]

/-- Homotopies compose. -/
def trans {k : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) (H' : TwoTermHomotopy g k) :
    TwoTermHomotopy f k where
  h := H.h + H'.h
  h0 := by rw [← sub_add_sub_cancel _ g.f0, H.h0, H'.h0, LinearMap.add_comp]
  h1 := by rw [← sub_add_sub_cancel _ g.f1, H.h1, H'.h1, LinearMap.comp_add]

/-- Precomposition of a homotopy with a chain map. -/
def compRight {e : TwoTermHom dS dP} (H : TwoTermHomotopy f g) :
    TwoTermHomotopy (f.comp e) (g.comp e) where
  h := H.h ∘ₗ e.f1
  h0 := by
    simp only [TwoTermHom.comp_f0]
    rw [← LinearMap.sub_comp, H.h0]
    ext p
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [← e.comm_apply]
  h1 := by
    simp only [TwoTermHom.comp_f1]
    rw [← LinearMap.sub_comp, H.h1, LinearMap.comp_assoc]

/-- Postcomposition of a homotopy with a chain map. -/
def compLeft {e : TwoTermHom dQ dS} (H : TwoTermHomotopy f g) :
    TwoTermHomotopy (e.comp f) (e.comp g) where
  h := e.f0 ∘ₗ H.h
  h0 := by
    simp only [TwoTermHom.comp_f0]
    rw [← LinearMap.comp_sub, H.h0, LinearMap.comp_assoc]
  h1 := by
    simp only [TwoTermHom.comp_f1]
    rw [← LinearMap.comp_sub, H.h1]
    ext q
    simp only [LinearMap.coe_comp, Function.comp_apply]
    rw [e.comm_apply]

end TwoTermHomotopy

/-- **Homotopic chain maps induce the same map on `H⁰`.** -/
theorem H0map_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    f.H0map = g.H0map := by
  ext ⟨p, hp⟩
  have hp' : dP p = 0 := hp
  have := H.h0_apply p
  rw [hp', map_zero, sub_eq_zero] at this
  exact this

/-- **Homotopic chain maps induce the same map on `H¹`.** -/
theorem H1map_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    f.H1map = g.H1map := by
  ext q
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
    TwoTermHom.H1map_mk]
  rw [Submodule.Quotient.eq, H.h1_apply]
  exact LinearMap.mem_range_self _ _

/-! ### Quasi-isomorphisms -/

/-- A chain map of two-term complexes is a **quasi-isomorphism** if the induced maps on
`H⁰ = ker` and on `H¹ = coker` are bijective (i.e. isomorphisms of `R`-modules). -/
def IsQuasiIso (f : TwoTermHom dP dQ) : Prop :=
  Function.Bijective f.H0map ∧ Function.Bijective f.H1map

variable (dP) in
/-- The identity is a quasi-isomorphism. -/
theorem isQuasiIso_id : IsQuasiIso (TwoTermHom.id dP) := by
  refine ⟨?_, ?_⟩
  · rw [TwoTermHom.H0map_id]; exact Function.bijective_id
  · rw [TwoTermHom.H1map_id]; exact Function.bijective_id

/-- A composite of quasi-isomorphisms is a quasi-isomorphism. -/
theorem IsQuasiIso.comp {g : TwoTermHom dQ dS} {f : TwoTermHom dP dQ} (hg : IsQuasiIso g)
    (hf : IsQuasiIso f) : IsQuasiIso (g.comp f) := by
  refine ⟨?_, ?_⟩
  · rw [TwoTermHom.H0map_comp, LinearMap.coe_comp]; exact hg.1.comp hf.1
  · rw [TwoTermHom.H1map_comp, LinearMap.coe_comp]; exact hg.2.comp hf.2

/-- Homotopic maps: one is a quasi-isomorphism iff the other is. -/
theorem IsQuasiIso.of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g)
    (hf : IsQuasiIso f) : IsQuasiIso g := by
  rw [IsQuasiIso, ← H0map_eq_of_homotopy H, ← H1map_eq_of_homotopy H]
  exact hf

/-- An isomorphism of complexes (both components bijective) is a quasi-isomorphism. -/
theorem isQuasiIso_of_bijective (f : TwoTermHom dP dQ) (h0 : Function.Bijective f.f0)
    (h1 : Function.Bijective f.f1) : IsQuasiIso f := by
  refine ⟨⟨fun x y hxy => Subtype.ext (h0.1 (congrArg Subtype.val hxy)), fun y => ?_⟩, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := h0.2 y.1
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    have hy : dQ y.1 = 0 := y.2
    rw [LinearMap.mem_ker]
    apply h1.1
    rw [map_zero, ← f.comm_apply, hp, hy]
  · intro x y hxy
    induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    rw [TwoTermHom.H1map_mk, TwoTermHom.H1map_mk, Submodule.Quotient.eq] at hxy
    obtain ⟨q, hq⟩ := hxy
    obtain ⟨p, rfl⟩ := h0.2 q
    rw [Submodule.Quotient.eq]
    refine ⟨p, h1.1 ?_⟩
    rw [← f.comm_apply, hq, map_sub]
  · intro y
    induction y using Submodule.Quotient.induction_on with | _ b =>
    obtain ⟨a, rfl⟩ := h1.2 b
    exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- A **chain-homotopy equivalence** of two-term complexes. -/
structure TwoTermHomotopyEquiv (dP : P0 →ₗ[R] P1) (dQ : Q0 →ₗ[R] Q1) where
  /-- The forward chain map. -/
  hom : TwoTermHom dP dQ
  /-- The backward chain map. -/
  inv : TwoTermHom dQ dP
  /-- `inv ∘ hom ≃ id`. -/
  homInvId : TwoTermHomotopy (inv.comp hom) (TwoTermHom.id dP)
  /-- `hom ∘ inv ≃ id`. -/
  invHomId : TwoTermHomotopy (hom.comp inv) (TwoTermHom.id dQ)

namespace TwoTermHomotopyEquiv

/-- The forward map of a chain-homotopy equivalence is a quasi-isomorphism. -/
theorem isQuasiIso (e : TwoTermHomotopyEquiv dP dQ) : IsQuasiIso e.hom := by
  have a0 := H0map_eq_of_homotopy e.homInvId
  have b0 := H0map_eq_of_homotopy e.invHomId
  have a1 := H1map_eq_of_homotopy e.homInvId
  have b1 := H1map_eq_of_homotopy e.invHomId
  rw [TwoTermHom.H0map_comp, TwoTermHom.H0map_id] at a0 b0
  rw [TwoTermHom.H1map_comp, TwoTermHom.H1map_id] at a1 b1
  refine ⟨⟨fun x y h => ?_, fun y => ⟨e.inv.H0map y, ?_⟩⟩,
    ⟨fun x y h => ?_, fun y => ⟨e.inv.H1map y, ?_⟩⟩⟩
  · have hx := congrArg (fun k => k x) a0
    have hy := congrArg (fun k => k y) a0
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hx hy
    rw [← hx, ← hy, h]
  · exact congrArg (fun k => k y) b0
  · have hx := congrArg (fun k => k x) a1
    have hy := congrArg (fun k => k y) a1
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at hx hy
    rw [← hx, ← hy, h]
  · exact congrArg (fun k => k y) b1

/-- The reversed homotopy equivalence. -/
def symm (e : TwoTermHomotopyEquiv dP dQ) : TwoTermHomotopyEquiv dQ dP where
  hom := e.inv
  inv := e.hom
  homInvId := e.invHomId
  invHomId := e.homInvId

end TwoTermHomotopyEquiv

end ArithCoh
