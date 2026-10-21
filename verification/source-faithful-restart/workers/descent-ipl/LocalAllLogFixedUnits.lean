import LocalAllLogNormedInterpretation
import ActualOriginalAllLogDiagramLinksUnits

/-!
# The SAME chosen field-output on every fixed raw-unit and own-mu group

The finite field/Galois interpretation already chosen for the original
predecessor capsule forces maps on the actual closure units fixed by EVERY
source subgroup. Each group is quotiented by ITS OWN torsion only afterwards.
Their actual conjugation pullbacks commute, including every representative of
an actual original orbit arrow. No fixed subgroup of an ambient quotient is
substituted. These maps form a derived arithmetic component, not the full
original horizontal Lambda or a source-existence theorem for that Lambda.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.LocalAllLogFixedUnits
open NumberField Iut.LocalConstruct Iut.Frobenioid CategoryTheory
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages
open LocalAllLogNormedInterpretation

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (I : FieldInterpretation h27 S j C)
  (p : Nat.Primes) (a : Labels S.initial j)
  (w : ActualSourceDeterminantWeights.BaseFiber (F := Field h27 S) p)

local notation "Ksrc" => SuccessorGround h27 S p w
local notation "Kpre" => PredecessorGround h27 S j C p a w
local notation "e" => I.finiteInterpretation p a w
local notation "phi" => I.finiteGalois p a w

/-- The actual closure field map underlying this SAME chosen interpretation. -/
def physicalEquiv : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  (e).trans (closureLogEquiv p ((C.predecessor a).nativeLog p))

local notation "f" => physicalEquiv h27 S j C I p a w

theorem physicalEquiv_norm (x : PadicAlgCl p) : ‖f x‖ = ‖x‖ :=
  interpretation_norm p ((C.predecessor a).nativeLog p) e x

theorem physicalEquiv_equivariant (sigma : GK p Ksrc) (x : PadicAlgCl p) :
    f (sigma x) = phi sigma (f x) := by
  have he := congrArg (logFieldEquiv ((C.predecessor a).nativeLog p)) (I.finite_equivariant p a w sigma x)
  change logFieldEquiv ((C.predecessor a).nativeLog p) (e (sigma x)) = logFieldEquiv ((C.predecessor a).nativeLog p)
    ((logFieldEquiv ((C.predecessor a).nativeLog p)).symm (phi sigma (logFieldEquiv ((C.predecessor a).nativeLog p) (e x)))) at he
  change logFieldEquiv ((C.predecessor a).nativeLog p) (e (sigma x)) =
    phi sigma (logFieldEquiv ((C.predecessor a).nativeLog p) (e x))
  exact he.trans ((logFieldEquiv ((C.predecessor a).nativeLog p)).apply_symm_apply _)

/-- The induced equivalence on actual raw norm-one closure units. -/
def unitEquiv : UnitsBar p ≃* UnitsBar p where
  toFun x := ⟨Units.mapEquiv (f).toMulEquiv x.val,by
    change ‖f (x.val : PadicAlgCl p)‖ = 1
    rw [physicalEquiv_norm,x.property]⟩
  invFun y := ⟨(Units.mapEquiv (f).toMulEquiv).symm y.val,by
    change ‖(f).symm (y.val : PadicAlgCl p)‖ = 1
    have hn := physicalEquiv_norm h27 S j C I p a w ((f).symm y.val)
    rw [(f).apply_symm_apply] at hn
    exact hn.symm.trans y.property⟩
  left_inv x := Subtype.ext ((Units.mapEquiv (f).toMulEquiv).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((Units.mapEquiv (f).toMulEquiv).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext ((Units.mapEquiv (f).toMulEquiv).map_mul x.val y.val)

theorem unitEquiv_equivariant (sigma : GK p Ksrc) (x : UnitsBar p) :
    unitEquiv h27 S j C I p a w (sigma • x) =
      phi sigma • unitEquiv h27 S j C I p a w x := by
  apply Subtype.ext
  apply Units.ext
  exact physicalEquiv_equivariant h27 S j C I p a w sigma x.val

local notation "U" => unitEquiv h27 S j C I p a w

/-- The actual subgroup topology of raw units is retained. -/
theorem unitEquiv_continuous : Continuous U := by
  have hf : Continuous f :=
    (AddMonoidHomClass.isometry_of_norm f (physicalEquiv_norm h27 S j C I p a w)).continuous
  exact ((Units.continuous_map hf).comp continuous_subtype_val).subtype_mk _

theorem unitEquiv_inverse_continuous : Continuous (U).symm := by
  have hn (x : PadicAlgCl p) : ‖(f).symm x‖ = ‖x‖ := by
    have h := physicalEquiv_norm h27 S j C I p a w ((f).symm x)
    rw [(f).apply_symm_apply] at h
    exact h.symm
  have hf : Continuous (f).symm := (AddMonoidHomClass.isometry_of_norm (f).symm hn).continuous
  exact ((Units.continuous_map hf).comp continuous_subtype_val).subtype_mk _

/-- The image of a fixed raw group is the fixed raw group of the actual image
subgroup. All original open-cover subgroups are included in this statement. -/
def fixedUnitEquiv (H : Subgroup (GK p Ksrc)) :
    invariantUnits Ksrc H ≃* invariantUnits Kpre (H.map (phi).toMonoidHom) where
  toFun x := ⟨U x.val,by
    intro tau htau
    obtain ⟨sigma,hsigma,rfl⟩ := htau
    exact (unitEquiv_equivariant h27 S j C I p a w sigma x.val).symm.trans
      (congrArg (fun z : UnitsBar p => U z) (x.property sigma hsigma))⟩
  invFun y := ⟨(U).symm y.val,by
    intro sigma hsigma
    apply (U).injective
    calc
      U (sigma • (U).symm y.val) = phi sigma • U ((U).symm y.val) :=
        unitEquiv_equivariant h27 S j C I p a w sigma ((U).symm y.val)
      _ = phi sigma • y.val :=
        congrArg (fun z : UnitsBar p => phi sigma • z) ((U).apply_symm_apply y.val)
      _ = y.val := y.property (phi sigma) ⟨sigma,hsigma,rfl⟩
      _ = U ((U).symm y.val) := ((U).apply_symm_apply y.val).symm⟩
  left_inv x := Subtype.ext ((U).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((U).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext ((U).map_mul x.val y.val)

theorem fixedUnitEquiv_continuous (H : Subgroup (GK p Ksrc)) :
    Continuous (fixedUnitEquiv h27 S j C I p a w H) :=
  ((unitEquiv_continuous h27 S j C I p a w).comp continuous_subtype_val).subtype_mk _

theorem fixedUnitEquiv_inverse_continuous (H : Subgroup (GK p Ksrc)) :
    Continuous (fixedUnitEquiv h27 S j C I p a w H).symm :=
  ((unitEquiv_inverse_continuous h27 S j C I p a w).comp continuous_subtype_val).subtype_mk _

/-- The own-stage torsion quotients, with no ambient-invariants substitution. -/
def fixedMuEquiv (H : Subgroup (GK p Ksrc)) :
    (invariantUnits Ksrc H ⧸ CommGroup.torsion (invariantUnits Ksrc H)) ≃*
      (invariantUnits Kpre (H.map (phi).toMonoidHom) ⧸
        CommGroup.torsion (invariantUnits Kpre (H.map (phi).toMonoidHom))) :=
  QuotientGroup.congr _ _ (fixedUnitEquiv h27 S j C I p a w H)
    (fixedUnitEquiv h27 S j C I p a w H).map_torsion

/-- Actual quotient topologies, not a chosen discrete topology. -/
theorem fixedMuEquiv_continuous (H : Subgroup (GK p Ksrc)) :
    Continuous (fixedMuEquiv h27 S j C I p a w H) := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp (fixedUnitEquiv_continuous h27 S j C I p a w H)

theorem fixedMuEquiv_inverse_continuous (H : Subgroup (GK p Ksrc)) :
    Continuous (fixedMuEquiv h27 S j C I p a w H).symm := by
  apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp
    (fixedUnitEquiv_inverse_continuous h27 S j C I p a w H)

section Pullback
variable {q : ℕ} [Fact q.Prime]
  {K : IntermediateField ℚ_[q] (PadicAlgCl q)}

/-- The ORIGINAL conjugation pullback on fixed raw units, retaining its
true subgroup condition. For an actual orbit arrow this is `OrbitHom.conj_mem`. -/
def fixedPullback (H J : Subgroup (GK q K)) (g : GK q K)
    (hg : ∀ sigma ∈ H, g⁻¹ * (sigma * g) ∈ J) :
    invariantUnits K J →* invariantUnits K H where
  toFun x := ⟨g • x.val,by
    intro sigma hsigma
    have hrel : sigma * g = g * (g⁻¹ * (sigma * g)) := by group
    rw [← mul_smul,hrel,mul_smul,x.property _ (hg sigma hsigma)]⟩
  map_one' := Subtype.ext (smul_one g)
  map_mul' x y := Subtype.ext (smul_mul' g x.val y.val)
/-- Pullback is taken AFTER the actual fixed group's own torsion quotient. -/
def fixedMuPullback (H J : Subgroup (GK q K)) (g : GK q K)
    (hg : ∀ sigma ∈ H, g⁻¹ * (sigma * g) ∈ J) :
    (invariantUnits K J ⧸ CommGroup.torsion (invariantUnits K J)) →*
      (invariantUnits K H ⧸ CommGroup.torsion (invariantUnits K H)) :=
  QuotientGroup.map _ _ (fixedPullback H J g hg) (CommGroup.le_comap_torsion _)
end Pullback

/-- The same actual conjugation condition is forced for the transported
subgroups; no second independently chosen cover arrow is an input. -/
theorem mapped_conjugation (H J : Subgroup (GK p Ksrc)) (g : GK p Ksrc)
    (hg : ∀ sigma ∈ H, g⁻¹ * (sigma * g) ∈ J) :
    ∀ tau ∈ H.map (phi).toMonoidHom,
      (phi g)⁻¹ * (tau * phi g) ∈ J.map (phi).toMonoidHom := by
  intro tau htau
  obtain ⟨sigma,hsigma,rfl⟩ := htau
  refine ⟨g⁻¹ * (sigma * g),hg sigma hsigma,?_⟩
  change phi (g⁻¹ * (sigma * g)) = (phi g)⁻¹ * (phi sigma * phi g)
  simp only [map_mul,map_inv]

/-- ALL fixed-raw-unit pullbacks commute with the same field/Galois interpretation. -/
theorem fixedPullback_square (H J : Subgroup (GK p Ksrc)) (g : GK p Ksrc)
    (hg : ∀ sigma ∈ H, g⁻¹ * (sigma * g) ∈ J) (x : invariantUnits Ksrc J) :
    fixedUnitEquiv h27 S j C I p a w H (fixedPullback H J g hg x) =
      fixedPullback (H.map (phi).toMonoidHom) (J.map (phi).toMonoidHom) (phi g)
        (mapped_conjugation h27 S j C I p a w H J g hg)
        (fixedUnitEquiv h27 S j C I p a w J x) := by
  apply Subtype.ext
  exact unitEquiv_equivariant h27 S j C I p a w g x.val

/-- The own-stage mu/Kummer square is DERIVED from the raw square on every
actual cover pullback. It is not imposed as a source compatibility field. -/
theorem fixedMuPullback_square (H J : Subgroup (GK p Ksrc)) (g : GK p Ksrc)
    (hg : ∀ sigma ∈ H, g⁻¹ * (sigma * g) ∈ J)
    (x : invariantUnits Ksrc J ⧸ CommGroup.torsion (invariantUnits Ksrc J)) :
    fixedMuEquiv h27 S j C I p a w H (fixedMuPullback H J g hg x) =
      fixedMuPullback (H.map (phi).toMonoidHom) (J.map (phi).toMonoidHom) (phi g)
        (mapped_conjugation h27 S j C I p a w H J g hg)
        (fixedMuEquiv h27 S j C I p a w J x) := by
  induction x using QuotientGroup.induction_on with
  | H x =>
    change QuotientGroup.mk' _
        (fixedUnitEquiv h27 S j C I p a w H (fixedPullback H J g hg x)) =
      QuotientGroup.mk' _
        (fixedPullback (H.map (phi).toMonoidHom) (J.map (phi).toMonoidHom) (phi g)
          (mapped_conjugation h27 S j C I p a w H J g hg)
          (fixedUnitEquiv h27 S j C I p a w J x))
    exact congrArg (QuotientGroup.mk' _)
      (fixedPullback_square h27 S j C I p a w H J g hg x)

/-- In particular the square holds on EVERY actual original connected-cover
arrow, retaining its genuine representative and its original subgroup condition. -/
theorem orbitPullback_square {A B : OrbitObj (GK p Ksrc)} (v : A ⟶ B)
    (x : invariantUnits Ksrc B.H) :
    fixedUnitEquiv h27 S j C I p a w A.H
      (fixedPullback A.H B.H (OrbitHom.rep v) (fun sigma hs => OrbitHom.conj_mem v hs) x) =
      fixedPullback (A.H.map (phi).toMonoidHom) (B.H.map (phi).toMonoidHom)
        (phi (OrbitHom.rep v))
        (mapped_conjugation h27 S j C I p a w A.H B.H (OrbitHom.rep v)
          (fun sigma hs => OrbitHom.conj_mem v hs))
        (fixedUnitEquiv h27 S j C I p a w B.H x) :=
  fixedPullback_square h27 S j C I p a w A.H B.H (OrbitHom.rep v)
    (fun sigma hs => OrbitHom.conj_mem v hs) x

end Iut.SourceFaithful.LocalAllLogFixedUnits
