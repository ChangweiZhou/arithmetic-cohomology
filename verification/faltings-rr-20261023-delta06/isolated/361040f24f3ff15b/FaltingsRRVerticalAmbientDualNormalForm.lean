import RequestProject.Faltings.ActualArithmeticChiCanonicalSections
import RequestProject.DRR.ReversedDual
import RequestProject.Arith.TwoTermQuasiIsoCore
import Mathlib.LinearAlgebra.Dual.Lemmas

/- 
Exact application of the already constructed kernel/free cohomology row
splittings to the ordinary negative-transpose differential. The original
boundary inclusion is retained. This file does NOT assert equality between the original and dual boundary
indices or a vertical canonical Euler correction. It identifies dual H1
torsion with the literal cokernel of the actual dual boundary inclusion.
No new supported complex, duality hypothesis, or supplied splitting is used. -/
noncomputable section
set_option autoImplicit false
open scoped nonZeroDivisors
open ArithCoh ArithCoh.Faltings.ActualRR

namespace ArithCoh.Faltings.RiemannRochConstruction

section ActualAmbientDifferential
variable {R P0 P1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P1] [Module.Projective R P1]
  (d : P0 →ₗ[R] P1)

private abbrev kernelSplit :=
  (cohomologyKernelRow d).split (actualKernelRowSection d)
private abbrev freeSplit :=
  (cohomologyFreeRow d).split (actualFreeRowSection d)
private abbrev boundarySection := (actualKernelRowSection d).1
private abbrev saturationRetraction : P1 →ₗ[R] saturatedBoundaries d :=
  (LinearMap.fst R (saturatedBoundaries d) (integralH1Free d)).comp
    (freeSplit d).symm.toLinearMap
abbrev actualDualBoundaryCokernel :=
  Module.Dual R (LinearMap.range d) ⧸
    LinearMap.range (actualBoundaryInclusion d).dualMap

private theorem differential_boundarySection (b : LinearMap.range d) :
    d (boundarySection d b) = b.val := by
  exact congrArg Subtype.val
    (LinearMap.congr_fun (actualKernelRowSection d).2 b)

private theorem saturationRetraction_subtype (s : saturatedBoundaries d) :
    saturationRetraction d s.val = s := by
  have hs : freeSplit d (s, 0) = s.val := by
    simp only [freeSplit, DRR.InsertionMaps.ExactRow.split_apply,
      cohomologyFreeRow, map_zero, add_zero, Submodule.subtype_apply]
  change ((freeSplit d).symm s.val).1 = s
  rw [← hs, LinearEquiv.symm_apply_apply]

/-- The actual cokernel coordinates before quotienting by the original
negative-transpose boundaries. The second coordinate uses the constructed
integral section of the original boundary projection. -/
private def dualCokernelCoordinates : Module.Dual R P0 →ₗ[R]
    Module.Dual R (LinearMap.ker d) × actualDualBoundaryCokernel d :=
  ((LinearMap.ker d).subtype.dualMap).prod
    ((LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ.comp
      (boundarySection d).dualMap)

private theorem dualCokernelCoordinates_surjective :
    Function.Surjective (dualCokernelCoordinates d) := by
  rintro ⟨a, q⟩
  obtain ⟨b, rfl⟩ :=
    (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ_surjective q
  let f : Module.Dual R P0 := (a.coprod b).comp (kernelSplit d).symm.toLinearMap
  refine ⟨f, Prod.ext ?_ ?_⟩
  · change (LinearMap.ker d).subtype.dualMap f = a
    ext x
    have hx : kernelSplit d (x, 0) = x.val := by
      simp only [kernelSplit, DRR.InsertionMaps.ExactRow.split_apply,
        cohomologyKernelRow, map_zero, add_zero, Submodule.subtype_apply]
    change (a.coprod b) ((kernelSplit d).symm x.val) = a x
    rw [← hx, LinearEquiv.symm_apply_apply]
    simp
  · change (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ
        ((boundarySection d).dualMap f) =
      (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ b
    congr 1
    ext x
    have hx : kernelSplit d (0, x) = boundarySection d x := by
      simp only [kernelSplit, DRR.InsertionMaps.ExactRow.split_apply,
        cohomologyKernelRow, map_zero, zero_add]
    change (a.coprod b) ((kernelSplit d).symm (boundarySection d x)) = b x
    rw [← hx, LinearEquiv.symm_apply_apply]
    simp

/-- The kernel is the ORIGINAL negative-transpose image. In particular,
no matrix-transpose torsion theorem is being applied to an unrelated map. -/
private theorem dualCokernelCoordinates_ker :
    LinearMap.ker (dualCokernelCoordinates d) = LinearMap.range (DRR.dualD d) := by
  ext f
  constructor
  · intro hf
    have hf0 : (LinearMap.ker d).subtype.dualMap f = 0 :=
      congrArg Prod.fst hf
    have hf1 : (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ
        ((boundarySection d).dualMap f) = 0 := congrArg Prod.snd hf
    obtain ⟨b, hb⟩ :=
      (Submodule.Quotient.mk_eq_zero
        (LinearMap.range (actualBoundaryInclusion d).dualMap)).mp hf1
    refine ⟨-(b.comp (saturationRetraction d)), ?_⟩
    ext x
    obtain ⟨⟨a, c⟩, rfl⟩ := (kernelSplit d).surjective x
    have ha : f a.val = 0 := LinearMap.congr_fun hf0 a
    have hc : b (actualBoundaryInclusion d c) = f (boundarySection d c) :=
      LinearMap.congr_fun hb c
    have hd : d (kernelSplit d (a, c)) = c.val := by
      change d (a.val + boundarySection d c) = c.val
      rw [map_add, a.property, zero_add, differential_boundarySection]
    change -(-(b (saturationRetraction d (d (kernelSplit d (a, c)))))) =
      f (kernelSplit d (a, c))
    rw [neg_neg, hd]
    have hs : saturationRetraction d c.val = actualBoundaryInclusion d c :=
      saturationRetraction_subtype d (actualBoundaryInclusion d c)
    rw [hs, hc]
    change f (boundarySection d c) = f (a.val + boundarySection d c)
    rw [map_add, ha, zero_add]
  · rintro ⟨g, rfl⟩
    apply Prod.ext
    · change (LinearMap.ker d).subtype.dualMap (DRR.dualD d g) = 0
      ext a
      change -(g (d a.val)) = 0
      rw [a.property, map_zero, neg_zero]
    · change (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ
        ((boundarySection d).dualMap (DRR.dualD d g)) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨-(g.comp (saturatedBoundaries d).subtype), ?_⟩
      ext c
      change -(g c.val) = -(g (d (boundarySection d c)))
      rw [differential_boundarySection]

/-- The actual dual-model H1, with its torsion presentation retained as a
separate cokernel. All maps arise from the existing integral row sections.
For the two native ambient models use d=M_I.d and d=M_O.d. -/
private def actualAmbientDualH1NormalEquiv :
    integralH1 (DRR.dualD d) ≃ₗ[R]
      Module.Dual R (LinearMap.ker d) × actualDualBoundaryCokernel d := by
  exact (Submodule.quotEquivOfEq _ _ (dualCokernelCoordinates_ker d).symm).trans
    ((dualCokernelCoordinates d).quotKerEquivOfSurjective
      (dualCokernelCoordinates_surjective d))


private theorem actualAmbientDualH1Normal_fst_torsion
    (x : integralH1Torsion (DRR.dualD d)) :
    (actualAmbientDualH1NormalEquiv d x.val).1 = 0 := by
  let e := actualAmbientDualH1NormalEquiv d
  obtain ⟨a, ha⟩ := x.property
  change (a : R) • x.val = 0 at ha
  have he : (a : R) • e x.val = 0 := by
    rw [← map_smul, ha, map_zero]
  have hf : (a : R) • (e x.val).1 = 0 := congrArg Prod.fst he
  ext y
  have hy : (a : R) * (e x.val).1 y = 0 := LinearMap.congr_fun hf y
  exact (mul_eq_zero.mp hy).resolve_left (nonZeroDivisors.ne_zero a.property)

/-- Restrict the literal normal form to torsion. This does not yet discard
the torsion operation on the actual dual-boundary cokernel: its finiteness
and finite index are the remaining arithmetic lattice comparison. -/
private def actualAmbientDualH1TorsionEquiv :
    integralH1Torsion (DRR.dualD d) ≃ₗ[R]
      Submodule.torsion R (actualDualBoundaryCokernel d) := by
  let e := actualAmbientDualH1NormalEquiv d
  refine
    { toFun := fun x => ⟨(e x.val).2, by
        obtain ⟨a, ha⟩ := x.property
        change (a : R) • x.val = 0 at ha
        refine ⟨a, ?_⟩
        have he : (a : R) • e x.val = 0 := by
          rw [← map_smul, ha, map_zero]
        exact congrArg Prod.snd he⟩
      invFun := fun z => ⟨e.symm (0, z.val), by
        obtain ⟨a, ha⟩ := z.property
        change (a : R) • z.val = 0 at ha
        refine ⟨a, ?_⟩
        change (a : R) • e.symm (0, z.val) = 0
        rw [← map_smul]
        change e.symm ((a : R) • 0, (a : R) • z.val) = 0
        rw [smul_zero, ha]
        exact e.symm.map_zero⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply e.injective
        change e (e.symm (0, (e x.val).2)) = e x.val
        rw [e.apply_symm_apply]
        exact Prod.ext (actualAmbientDualH1Normal_fst_torsion d x).symm rfl
      right_inv := by
        intro z
        apply Subtype.ext
        change (e (e.symm (0, z.val))).2 = z.val
        rw [e.apply_symm_apply]
      map_add' := by
        intro x y
        apply Subtype.ext
        exact congrArg Prod.snd (e.map_add x.val y.val)
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact congrArg Prod.snd (e.map_smul r x.val) }

/-- A common nonzero annihilator of the actual H1 torsion multiplies the
saturated boundaries into the actual boundaries. Applying any boundary
functional after this multiplication proves that the LITERAL dual-boundary
cokernel is torsion. No cardinal or determinant equality is used. -/
private theorem actualDualBoundaryCokernel_isTorsion :
    Module.IsTorsion R (actualDualBoundaryCokernel d) := by
  obtain ⟨a, ha, hna⟩ :=
    Submodule.annihilator_top_inter_nonZeroDivisors
      (R := R) (M := integralH1Torsion d)
      (Submodule.torsion_isTorsion (R := R) (M := integralH1 d))
  have kills (s : saturatedBoundaries d) :
      a • s.val ∈ LinearMap.range d := by
    have h := (Submodule.mem_annihilator.mp ha)
      (saturatedBoundaryClass d s) (Submodule.mem_top :
        saturatedBoundaryClass d s ∈ (⊤ : Submodule R (integralH1Torsion d)))
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mp
    change (LinearMap.range d).mkQ (a • s.val) = 0
    rw [map_smul]
    exact congrArg Subtype.val h
  let multiplyIntoBoundary : saturatedBoundaries d →ₗ[R] LinearMap.range d :=
    { toFun := fun s => ⟨a • s.val, kills s⟩
      map_add' := by intro x y; apply Subtype.ext; exact smul_add a x.val y.val
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact smul_comm a r x.val }
  intro x
  obtain ⟨b, rfl⟩ :=
    (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ_surjective x
  refine ⟨⟨a, hna⟩, ?_⟩
  change a • (LinearMap.range (actualBoundaryInclusion d).dualMap).mkQ b = 0
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨b.comp multiplyIntoBoundary, ?_⟩
  ext c
  change b (a • c) = a • b c
  exact b.map_smul a c

/-- The dual-model H1 torsion is exactly the cokernel of the dual of the
ACTUAL inclusion range(d) into saturatedBoundaries(d). This is the precise
carrier to which the O_K dual determinant / finite-index comparison applies. -/
def actualAmbientDualH1TorsionCokernelEquiv :
    integralH1Torsion (DRR.dualD d) ≃ₗ[R] actualDualBoundaryCokernel d := by
  have ht : Submodule.torsion R (actualDualBoundaryCokernel d) = ⊤ := by
    apply top_unique
    intro x _
    exact actualDualBoundaryCokernel_isTorsion d (x := x)
  exact (actualAmbientDualH1TorsionEquiv d).trans
    ((LinearEquiv.ofEq _ _ ht).trans Submodule.topEquiv)

/-- The remaining arithmetic identity is now ONLY equality of the original
and dual boundary indices. The dual model's original torsion carrier has
already been transported by an explicit integral linear equivalence. -/
theorem actualAmbientDualH1Torsion_card_eq_dualBoundaryIndex :
    Nat.card (integralH1Torsion (DRR.dualD d)) =
      Nat.card (Module.Dual R (LinearMap.range d) ⧸
        LinearMap.range (actualBoundaryInclusion d).dualMap) :=
  Nat.card_congr (actualAmbientDualH1TorsionCokernelEquiv d).toEquiv

/-- The canonical free-dual H1 restriction, not depending on the chosen
boundary section: on the original quotient representative it is literal
restriction of a P0-functional to ker(d). -/
def actualAmbientDualH1Restriction :
    integralH1 (DRR.dualD d) →ₗ[R] Module.Dual R (LinearMap.ker d) :=
  (LinearMap.fst R _ _).comp (actualAmbientDualH1NormalEquiv d).toLinearMap

@[simp] theorem actualAmbientDualH1Restriction_mk
    (φ : Module.Dual R P0) (x : LinearMap.ker d) :
    actualAmbientDualH1Restriction d
      ((LinearMap.range (DRR.dualD d)).mkQ φ) x = φ x.val := rfl

private theorem actualAmbientDualH1Restriction_surjective :
    Function.Surjective (actualAmbientDualH1Restriction d) := by
  intro φ
  exact ⟨(actualAmbientDualH1NormalEquiv d).symm (φ, 0), by
    change ((actualAmbientDualH1NormalEquiv d)
      ((actualAmbientDualH1NormalEquiv d).symm (φ, 0))).1 = φ
    rw [LinearEquiv.apply_symm_apply]⟩

private theorem actualAmbientDualH1Restriction_ker :
    LinearMap.ker (actualAmbientDualH1Restriction d) =
      integralH1Torsion (DRR.dualD d) := by
  let e := actualAmbientDualH1NormalEquiv d
  ext x
  constructor
  · intro hx
    have hx0 : (e x).1 = 0 := hx
    obtain ⟨a, ha⟩ := actualDualBoundaryCokernel_isTorsion d (x := (e x).2)
    refine ⟨a, ?_⟩
    change (a : R) • x = 0
    apply e.injective
    rw [map_smul, map_zero]
    apply Prod.ext
    · change (a : R) • (e x).1 = 0
      rw [hx0, smul_zero]
    · exact ha
  · intro hx
    exact actualAmbientDualH1Normal_fst_torsion d ⟨x, hx⟩

/-- The actual free H1 of the reversed ordinary dual equals dual H0.
The formula on representatives fixes the natural restriction map, so these
are not independently chosen vector-space isomorphisms. -/
def actualAmbientDualH1FreeEquiv :
    integralH1Free (DRR.dualD d) ≃ₗ[R] Module.Dual R (LinearMap.ker d) :=
  (Submodule.quotEquivOfEq _ _ (actualAmbientDualH1Restriction_ker d).symm).trans
    ((actualAmbientDualH1Restriction d).quotKerEquivOfSurjective
      (actualAmbientDualH1Restriction_surjective d))

@[simp] theorem actualAmbientDualH1FreeEquiv_mk
    (φ : Module.Dual R P0) (x : LinearMap.ker d) :
    actualAmbientDualH1FreeEquiv d
      ((integralH1Torsion (DRR.dualD d)).mkQ
        ((LinearMap.range (DRR.dualD d)).mkQ φ)) x = φ x.val := rfl

/-- Pullback of a functional on the actual free H1 quotient. The result
is in the kernel of the original negative transpose. -/
private def actualFreeH1DualToDualH0 :
    Module.Dual R (integralH1Free d) →ₗ[R] TwoTermH0 (DRR.dualD d) :=
  (toIntegralH1Free d).dualMap.codRestrict _ (by
    intro ψ
    ext x
    change -(ψ (toIntegralH1Free d (d x))) = 0
    have hx : (LinearMap.range d).mkQ (d x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    change -(ψ ((integralH1Torsion d).mkQ ((LinearMap.range d).mkQ (d x)))) = 0
    rw [hx, map_zero, map_zero, neg_zero])

private theorem actualFreeH1DualToDualH0_bijective :
    Function.Bijective (actualFreeH1DualToDualH0 d) := by
  constructor
  · intro φ ψ h
    apply LinearMap.dualMap_injective_of_surjective (toIntegralH1Free_surjective d)
    exact congrArg Subtype.val h
  · intro φ
    have hboundary : LinearMap.range d ≤ LinearMap.ker φ.val := by
      rintro y ⟨x, rfl⟩
      have hx := LinearMap.congr_fun φ.property x
      change -(φ.val (d x)) = 0 at hx
      exact neg_eq_zero.mp hx
    let f : integralH1 d →ₗ[R] R := (LinearMap.range d).liftQ φ.val hboundary
    have ht : integralH1Torsion d ≤ LinearMap.ker f := by
      intro x hx
      obtain ⟨a, ha⟩ := hx
      change (a : R) • x = 0 at ha
      have h : (a : R) * f x = 0 := by
        change (a : R) • f x = 0
        rw [← map_smul, ha, map_zero]
      exact (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero a.property)
    refine ⟨(integralH1Torsion d).liftQ f ht, ?_⟩
    apply Subtype.ext
    ext x
    rfl

/-- The actual dual H0 equals dual free H1 by its literal quotient pullback.
Together with actualAmbientDualH1FreeEquiv this supplies both natural free
cohomology readbacks of the ambient negative-transpose model. -/
def actualAmbientDualH0FreeEquiv :
    TwoTermH0 (DRR.dualD d) ≃ₗ[R] Module.Dual R (integralH1Free d) :=
  (LinearEquiv.ofBijective (actualFreeH1DualToDualH0 d)
    (actualFreeH1DualToDualH0_bijective d)).symm

@[simp] theorem actualAmbientDualH0FreeEquiv_symm_apply
    (ψ : Module.Dual R (integralH1Free d)) (x : P1) :
    ((actualAmbientDualH0FreeEquiv d).symm ψ).val x = ψ (toIntegralH1Free d x) := rfl

theorem actualAmbientDualH0FreeEquiv_apply
    (φ : TwoTermH0 (DRR.dualD d)) (x : P1) :
    actualAmbientDualH0FreeEquiv d φ (toIntegralH1Free d x) = φ.val x := by
  exact congrArg (fun z : TwoTermH0 (DRR.dualD d) => z.val x)
    ((actualAmbientDualH0FreeEquiv d).symm_apply_apply φ)

end ActualAmbientDifferential
end ArithCoh.Faltings.RiemannRochConstruction
