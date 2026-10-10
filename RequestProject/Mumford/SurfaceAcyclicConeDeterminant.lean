module

public import RequestProject.Mumford.SurfaceFiniteDeterminantModel
public import RequestProject.DRR.InsertionMaps.ExactRow

/-! Actual four-term mapping cones of three-term quasi-isomorphisms and their integral determinants. -/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.SurfaceAcyclicConeDeterminant
open SerreLambda DRR DRR.InsertionMaps SurfaceFiniteModel SurfaceDeterminantInsertion

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 P2 Q0 Q1 Q2 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1] [AddCommGroup Q2] [Module R Q2]
  {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {q0 : Q0 →ₗ[R] Q1} {q1 : Q1 →ₗ[R] Q2}
  (hp : p1 ∘ₗ p0 = 0) (hq : q1 ∘ₗ q0 = 0)
  (f : ThreeTermHom p0 p1 q0 q1)

/-- The ordered cone starts with the original source degree zero. -/
def coneFirst : P0 →ₗ[R] Q0 × P1 := f.f0.prod (-p0)

/-- The middle cone differential retains both original differentials and the degree-one comparison. -/
def coneMiddle : (Q0 × P1) →ₗ[R] Q1 × P2 :=
  (LinearMap.coprod q0 f.f1).prod ((-p1) ∘ₗ LinearMap.snd R Q0 P1)

/-- The final cone differential retains the actual degree-two comparison. -/
def coneLast : (Q1 × P2) →ₗ[R] Q2 := LinearMap.coprod q1 f.f2

@[simp] theorem coneFirst_apply (x : P0) : coneFirst f x = (f.f0 x, -p0 x) := rfl
@[simp] theorem coneMiddle_apply (z : Q0 × P1) :
    coneMiddle f z = (q0 z.1 + f.f1 z.2, -p1 z.2) := rfl
@[simp] theorem coneLast_apply (z : Q1 × P2) : coneLast f z = q1 z.1 + f.f2 z.2 := rfl

include hp in
theorem coneMiddle_first_zero : coneMiddle f ∘ₗ coneFirst f = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change q0 (f.f0 x) + f.f1 (-p0 x) = 0
    rw [map_neg, ← LinearMap.comp_apply, f.comm01, LinearMap.comp_apply]
    exact add_neg_cancel _
  · change -p1 (-p0 x) = 0
    rw [map_neg, neg_neg]
    exact LinearMap.congr_fun hp x

include hq in
theorem coneLast_middle_zero : coneLast f ∘ₗ coneMiddle f = 0 := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change q1 (q0 x + f.f1 y) + f.f2 (-p1 y) = 0
  rw [map_add, map_neg, ← LinearMap.comp_apply, hq, LinearMap.zero_apply, zero_add,
    ← LinearMap.comp_apply, f.comm12, LinearMap.comp_apply]
  exact add_neg_cancel _

variable (h01 : IsQuasiIso (f.cyclesHom hp hq)) (h2 : Function.Bijective f.H2map)

include hp hq h01 in
/-- Injectivity of the first cone map comes from the actual H0 comparison. -/
theorem coneFirst_injective : Function.Injective (coneFirst f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx0 : f.f0 x = 0 := congrArg Prod.fst hx
  have hx1 : p0 x = 0 := neg_eq_zero.mp (congrArg Prod.snd hx)
  exact (coneCriterion (f.cyclesHom hp hq) h01).inj0 x (Subtype.ext hx1) hx0

include hp hq h01 in
/-- Exactness in cone degree zero uses the genuine cycle H0/H1 comparison. -/
theorem coneFirst_middle_exact : Function.Exact (coneFirst f) (coneMiddle f) := by
  rintro ⟨x,y⟩
  constructor
  · intro hxy
    have hy : p1 y = 0 := neg_eq_zero.mp (congrArg Prod.snd hxy)
    have hsum : q0 x + f.f1 y = 0 := congrArg Prod.fst hxy
    let z : LinearMap.ker p1 × Q0 := (⟨y,hy⟩,x)
    have hz : coneOut (cyclesBoundary q0 q1 hq) (f.cyclesHom hp hq).f1 z = 0 := by
      apply Subtype.ext
      change f.f1 y + q0 x = 0
      simpa only [add_comm] using hsum
    obtain ⟨w, hw⟩ := (cone_exact (coneCriterion (f.cyclesHom hp hq) h01) z).mp hz
    refine ⟨w, Prod.ext ?_ ?_⟩
    · exact congrArg Prod.snd hw
    · exact congrArg (fun z : LinearMap.ker p1 × Q0 => (z.1 : P1)) hw
  · rintro ⟨w, hw⟩
    rw [← hw]
    exact LinearMap.congr_fun (coneMiddle_first_zero hp f) w

include hp hq h01 h2 in
/-- Exactness in cone degree one uses H2 injectivity and H1 surjectivity, with torsion retained. -/
theorem coneMiddle_last_exact : Function.Exact (coneMiddle f) (coneLast f) := by
  rintro ⟨x,y⟩
  constructor
  · intro hxy
    change q1 x + f.f2 y = 0 at hxy
    have hfy : f.f2 y ∈ LinearMap.range q1 :=
      ⟨-x, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hxy).symm⟩
    have hc : f.H2map (Submodule.Quotient.mk y) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range q1)).mpr hfy
    have hy : y ∈ LinearMap.range p1 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range p1)).mp
        (h2.1 (hc.trans (map_zero f.H2map).symm))
    obtain ⟨w, rfl⟩ := hy
    have hz : q1 (x + f.f1 w) = 0 := by
      rw [map_add, ← LinearMap.comp_apply, f.comm12, LinearMap.comp_apply]
      exact hxy
    let z : LinearMap.ker q1 := ⟨x + f.f1 w,hz⟩
    obtain ⟨t, ht⟩ := (coneCriterion (f.cyclesHom hp hq) h01).surj1 z
    obtain ⟨v, hv⟩ := ht
    have hv' : q0 v = x + f.f1 w - f.f1 t := congrArg Subtype.val hv
    refine ⟨(v,-w + t), Prod.ext ?_ ?_⟩
    · change q0 v + f.f1 (-w + t) = x
      rw [hv', map_add, map_neg]
      abel
    · change -p1 (-w + t) = p1 w
      rw [map_add, map_neg, t.property, add_zero, neg_neg]
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact LinearMap.congr_fun (coneLast_middle_zero hq f) w

include h2 in
/-- Surjectivity of the last cone map comes from the actual H2 quotient map. -/
theorem coneLast_surjective : Function.Surjective (coneLast f) := by
  intro z
  obtain ⟨y,hy⟩ := h2.2 (Submodule.Quotient.mk z)
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hm : z - f.f2 y ∈ LinearMap.range q1 := by
    simpa only [neg_sub] using (LinearMap.range q1).neg_mem
      ((Submodule.Quotient.eq (LinearMap.range q1)).mp hy)
  obtain ⟨x,hx⟩ := hm
  refine ⟨(x,y), ?_⟩
  change q1 x + f.f2 y = z
  rw [hx]
  abel

/-- The genuine cycle module in the actual four-term cone. -/
abbrev coneCycles := LinearMap.ker (coneLast f)

/-- The first short exact row is obtained by restricting the actual middle cone differential. -/
def coneLeftRow : ExactRow R P0 (Q0 × P1) (coneCycles f) where
  i := coneFirst f
  q := (coneMiddle f).codRestrict _ (fun z => LinearMap.congr_fun (coneLast_middle_zero hq f) z)
  injective := coneFirst_injective hp hq f h01
  surjective z := by
    obtain ⟨w,hw⟩ := (coneMiddle_last_exact hp hq f h01 h2 z.val).mp z.property
    exact ⟨w, Subtype.ext hw⟩
  exact z := by
    constructor
    · intro hz
      exact (coneFirst_middle_exact hp hq f h01 z).mp (congrArg Subtype.val hz)
    · rintro ⟨w,rfl⟩
      apply Subtype.ext
      exact LinearMap.congr_fun (coneMiddle_first_zero hp f) w

/-- The second short exact row uses the actual final cone map and its literal kernel. -/
def coneRightRow : ExactRow R (coneCycles f) (Q1 × P2) Q2 where
  i := (coneCycles f).subtype
  q := coneLast f
  injective := Subtype.val_injective
  surjective := coneLast_surjective f h2
  exact z := by
    constructor
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.property

include h2 in
/-- The actual cone cycles are projective because the final exact row splits integrally. -/
theorem coneCycles_projective [Module.Projective R Q1] [Module.Projective R P2]
    [Module.Projective R Q2] : Module.Projective R (coneCycles f) := by
  let E := coneRightRow f h2
  let s := E.chooseSection
  apply Module.Projective.of_split E.i
    (LinearMap.fst R (coneCycles f) Q2 ∘ₗ (E.split s).symm.toLinearMap)
  apply LinearMap.ext
  intro z
  change ((E.split s).symm (E.i z)).1 = z
  have hz : E.split s (z,0) = E.i z := by simp
  rw [← hz, LinearEquiv.symm_apply_apply]

section Determinants
variable {K : Type u} [Field K] [Algebra R K]
  [IsDedekindDomain R] [IsFractionRing R K]

/-- Product determinant coordinates come from the actual integral product equivalence. -/
def productFrame {A B : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B) :
    IntegralDeterminantData R K (A × B) where
  rank := a.rank + b.rank
  basis := (finProdBasis a.basis b.basis).map (genericRowSplit (K := K) (LinearEquiv.refl R (A × B)))
  lattice := a.lattice * b.lattice
  lattice_eq := by
    rw [← genericRowSplit_lattices (K := K) (LinearEquiv.refl R (A × B)), detIdeal_map_basis]
    simp only [finProdBasis, detIdeal_reindex, detIdeal_prod, ← a.lattice_eq, ← b.lattice_eq]
    rfl

variable [Module.Finite R Q1] [Module.Finite R P2]

/-- The auxiliary determinant lattice is produced from the genuine cone cycle module. -/
def coneCycleFrame : IntegralDeterminantData R K (coneCycles f) :=
  integralDeterminantData R K (coneCycles f)

variable (a0 : IntegralDeterminantData R K P0) (a1 : IntegralDeterminantData R K P1)
  (a2 : IntegralDeterminantData R K P2) (b0 : IntegralDeterminantData R K Q0)
  (b1 : IntegralDeterminantData R K Q1) (b2 : IntegralDeterminantData R K Q2)

/-- The scalar comes from determinants of the two actual cone splittings. -/
def coneDeterminantScalar
    (s0 : (coneLeftRow hp hq f h01 h2).Section) (s1 : (coneRightRow f h2).Section) : K :=
  rowScalar a0 (productFrame b0 a1) (coneCycleFrame f) (coneLeftRow hp hq f h01 h2) s0 *
    (rowScalar (coneCycleFrame f) (productFrame b1 a2) b2 (coneRightRow f h2) s1)⁻¹

theorem coneDeterminantScalar_ne_zero
    (s0 : (coneLeftRow hp hq f h01 h2).Section) (s1 : (coneRightRow f h2).Section) :
    coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1 ≠ 0 :=
  mul_ne_zero (rowScalar_ne_zero _ _ _ _ _) (inv_ne_zero (rowScalar_ne_zero _ _ _ _ _))

/-- Both integral sections disappear from the actual cone determinant scalar. -/
theorem coneDeterminantScalar_section_independent
    (s0 t0 : (coneLeftRow hp hq f h01 h2).Section)
    (s1 t1 : (coneRightRow f h2).Section) :
    coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 t0 t1 =
      coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1 := by
  unfold coneDeterminantScalar
  rw [rowScalar_section_independent a0 (productFrame b0 a1) (coneCycleFrame f)
      (coneLeftRow hp hq f h01 h2) s0 t0,
    rowScalar_section_independent (coneCycleFrame f) (productFrame b1 a2) b2
      (coneRightRow f h2) s1 t1]

/-- Cancellation happens in the actual invertible determinant lattices, retaining degree two. -/
theorem coneDeterminantScalar_lattices
    (s0 : (coneLeftRow hp hq f h01 h2).Section) (s1 : (coneRightRow f h2).Section) :
    (((b0.lattice * b1.lattice⁻¹) * b2.lattice : (Submodule R K)ˣ) : Submodule R K) =
      Submodule.span R {coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1} *
        (((a0.lattice * a1.lattice⁻¹) * a2.lattice : (Submodule R K)ˣ) : Submodule R K) := by
  let c0 := rowScalar a0 (productFrame b0 a1) (coneCycleFrame f)
    (coneLeftRow hp hq f h01 h2) s0
  let c1 := rowScalar (coneCycleFrame f) (productFrame b1 a2) b2 (coneRightRow f h2) s1
  let u0 : (Submodule R K)ˣ := Units.map (Submodule.spanSingleton R).toMonoidHom
    (Units.mk0 c0 (rowScalar_ne_zero _ _ _ _ _))
  let u1 : (Submodule R K)ˣ := Units.map (Submodule.spanSingleton R).toMonoidHom
    (Units.mk0 c1 (rowScalar_ne_zero _ _ _ _ _))
  have h0 : b0.lattice * a1.lattice = u0 * (a0.lattice * (coneCycleFrame f).lattice) :=
    Units.ext (rowScalar_lattices a0 (productFrame b0 a1) (coneCycleFrame f)
      (coneLeftRow hp hq f h01 h2) s0)
  have h1 : b1.lattice * a2.lattice = u1 * ((coneCycleFrame f).lattice * b2.lattice) :=
    Units.ext (rowScalar_lattices (coneCycleFrame f) (productFrame b1 a2) b2
      (coneRightRow f h2) s1)
  have hb0 : b0.lattice = u0 * (a0.lattice * (coneCycleFrame f).lattice) * a1.lattice⁻¹ := by
    rw [← h0]
    group
  have hb1 : b1.lattice = u1 * ((coneCycleFrame f).lattice * b2.lattice) * a2.lattice⁻¹ := by
    rw [← h1]
    group
  have h : (b0.lattice * b1.lattice⁻¹) * b2.lattice =
      (u0 * u1⁻¹) * ((a0.lattice * a1.lattice⁻¹) * a2.lattice) := by
    let z : (Submodule R K)ˣ := (coneCycleFrame f).lattice
    have hc : ∀ x y : (Submodule R K)ˣ, x * y = y * x :=
      fun x y => Units.ext (Submodule.mul_comm _ _)
    have hl : ∀ x y z : (Submodule R K)ˣ, x * (y * z) = y * (x * z) := by
      intro x y z
      rw [← mul_assoc, hc x y, mul_assoc]
    rw [hb0, hb1]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hl z⁻¹ u1⁻¹ b2.lattice,
      hl b2.lattice⁻¹ u1⁻¹ (z⁻¹ * b2.lattice),
      hl a2.lattice u1⁻¹ (b2.lattice⁻¹ * (z⁻¹ * b2.lattice)),
      hl a1.lattice⁻¹ u1⁻¹ (a2.lattice * (b2.lattice⁻¹ * (z⁻¹ * b2.lattice))),
      hl z u1⁻¹ (a1.lattice⁻¹ * (a2.lattice * (b2.lattice⁻¹ * (z⁻¹ * b2.lattice)))),
      hl a0.lattice u1⁻¹ (z * (a1.lattice⁻¹ * (a2.lattice * (b2.lattice⁻¹ * (z⁻¹ * b2.lattice))))),
      hl b2.lattice⁻¹ z⁻¹ b2.lattice,
      hl a2.lattice z⁻¹ (b2.lattice⁻¹ * b2.lattice),
      hl a1.lattice⁻¹ z⁻¹ (a2.lattice * (b2.lattice⁻¹ * b2.lattice))]
    simp only [mul_inv_cancel_left, inv_mul_cancel, mul_one]
  have hv := congrArg Units.val h
  simpa only [Units.val_mul, Units.coe_map, Units.coe_map_inv,
    Units.val_mk0, Units.val_inv_eq_inv_val, ← map_mul,
    Submodule.spanSingleton_apply, coneDeterminantScalar, c0, c1, u0, u1] using hv

/-- The raw ordered-cone determinant acts on the actual tensor/dual integral lines. -/
def coneDeterminantTransport
    (s0 : (coneLeftRow hp hq f h01 h2).Section) (s1 : (coneRightRow f h2).Section) :
    SurfaceLine a0.lattice a1.lattice a2.lattice ≃ₗ[R]
      SurfaceLine b0.lattice b1.lattice b2.lattice :=
  (surfaceCoordinates _ _ _).trans
    ((scalarLatticeEquiv
      (coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1)
      (coneDeterminantScalar_ne_zero hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1)
      _ _ (coneDeterminantScalar_lattices hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1)).trans
        (surfaceCoordinates _ _ _).symm)

/-- Every element retains the explicit coordinate determinant of the actual cone. -/
@[simp] theorem coneDeterminantTransport_coordinate
    (s0 : (coneLeftRow hp hq f h01 h2).Section) (s1 : (coneRightRow f h2).Section)
    (x : SurfaceLine a0.lattice a1.lattice a2.lattice) :
    (surfaceCoordinates b0.lattice b1.lattice b2.lattice
      (coneDeterminantTransport hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1 x) : K) =
    coneDeterminantScalar hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1 *
      (surfaceCoordinates a0.lattice a1.lattice a2.lattice x : K) := by
  simp only [coneDeterminantTransport, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, scalarLatticeEquiv_apply]

/-- Equality of actual line equivalences under changes of either integral cone section. -/
theorem coneDeterminantTransport_section_independent
    (s0 t0 : (coneLeftRow hp hq f h01 h2).Section)
    (s1 t1 : (coneRightRow f h2).Section) :
    coneDeterminantTransport hp hq f h01 h2 a0 a1 a2 b0 b1 b2 t0 t1 =
      coneDeterminantTransport hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 s1 := by
  apply LinearEquiv.ext
  intro x
  apply (surfaceCoordinates b0.lattice b1.lattice b2.lattice).injective
  apply Subtype.ext
  rw [coneDeterminantTransport_coordinate, coneDeterminantTransport_coordinate,
    coneDeterminantScalar_section_independent hp hq f h01 h2 a0 a1 a2 b0 b1 b2 s0 t0 s1 t1]

/-- Actual quasi-isomorphism plus projectivity produces the two integral sections internally. -/
def threeTermDeterminantTransport [Module.Projective R Q1] [Module.Projective R P2]
    [Module.Projective R Q2] :
    SurfaceLine a0.lattice a1.lattice a2.lattice ≃ₗ[R]
      SurfaceLine b0.lattice b1.lattice b2.lattice := by
  letI := coneCycles_projective f h2
  exact coneDeterminantTransport hp hq f h01 h2 a0 a1 a2 b0 b1 b2
    (coneLeftRow hp hq f h01 h2).chooseSection (coneRightRow f h2).chooseSection

end Determinants
end ArithCoh.Mumford.SurfaceAcyclicConeDeterminant
