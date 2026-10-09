module

public import RequestProject.BaseLinear.ProjectiveModel

/-! Finite projective models of actual three-term complexes over a Dedekind
domain. The middle and final cohomology modules may contain torsion. -/

@[expose] public section
noncomputable section

namespace ArithCoh.Mumford.SurfaceFiniteModel

universe u
variable {R : Type u} [CommRing R]
  {C0 C1 C2 P0 P1 P2 : Type u}
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2]

def cyclesBoundary (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) : C0 →ₗ[R] LinearMap.ker d1 :=
  d0.codRestrict _ (fun x => by
    change d1 (d0 x) = 0
    exact congrArg (fun f : C0 →ₗ[R] C2 => f x) hd)

/-- An actual map in every degree of a three-term complex. -/
structure ThreeTermHom (p0 : P0 →ₗ[R] P1) (p1 : P1 →ₗ[R] P2)
    (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) where
  f0 : P0 →ₗ[R] C0
  f1 : P1 →ₗ[R] C1
  f2 : P2 →ₗ[R] C2
  comm01 : d0 ∘ₗ f0 = f1 ∘ₗ p0
  comm12 : d1 ∘ₗ f1 = f2 ∘ₗ p1

namespace ThreeTermHom
variable {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {d0 : C0 →ₗ[R] C1} {d1 : C1 →ₗ[R] C2}
  (f : ThreeTermHom p0 p1 d0 d1)

def cyclesMap : LinearMap.ker p1 →ₗ[R] LinearMap.ker d1 :=
  (f.f1 ∘ₗ (LinearMap.ker p1).subtype).codRestrict _ (fun x => by
    change d1 (f.f1 x) = 0
    rw [← LinearMap.comp_apply, f.comm12, LinearMap.comp_apply, x.property, map_zero])

/-- Its genuine maps on H0 and H1 are a two-term comparison on cycles. -/
def cyclesHom (hp : p1 ∘ₗ p0 = 0) (hd : d1 ∘ₗ d0 = 0) :
    TwoTermHom (cyclesBoundary p0 p1 hp) (cyclesBoundary d0 d1 hd) where
  f0 := f.f0
  f1 := f.cyclesMap
  comm := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x) f.comm01

/-- The original final quotient map, including all cokernel torsion. -/
def H2map : (P2 ⧸ LinearMap.range p1) →ₗ[R] (C2 ⧸ LinearMap.range d1) :=
  Submodule.mapQ _ _ f.f2 (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f.f1 x, congrArg (fun g => g x) f.comm12⟩)

@[simp] theorem H2map_mk (x : P2) :
    f.H2map (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f.f2 x) := rfl

end ThreeTermHom

/-- A finite projective model with its actual comparison maps and all three
cohomology comparisons. H1 is the cycles quotient, and H2 is the final cokernel. -/
structure FiniteThreeTermModel (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2)
    (hd : d1 ∘ₗ d0 = 0) where
  P0 : Type u
  P1 : Type u
  P2 : Type u
  [acg0 : AddCommGroup P0]
  [acg1 : AddCommGroup P1]
  [acg2 : AddCommGroup P2]
  [mod0 : Module R P0]
  [mod1 : Module R P1]
  [mod2 : Module R P2]
  [fin0 : Module.Finite R P0]
  [fin1 : Module.Finite R P1]
  [fin2 : Module.Finite R P2]
  [proj0 : Module.Projective R P0]
  [proj1 : Module.Projective R P1]
  [proj2 : Module.Projective R P2]
  differential01 : P0 →ₗ[R] P1
  differential12 : P1 →ₗ[R] P2
  square_zero : differential12 ∘ₗ differential01 = 0
  toC : ThreeTermHom differential01 differential12 d0 d1
  quasiIso01 : IsQuasiIso (toC.cyclesHom square_zero hd)
  quasiIso2 : Function.Bijective toC.H2map

attribute [instance] FiniteThreeTermModel.acg0 FiniteThreeTermModel.acg1
  FiniteThreeTermModel.acg2 FiniteThreeTermModel.mod0 FiniteThreeTermModel.mod1
  FiniteThreeTermModel.mod2 FiniteThreeTermModel.fin0 FiniteThreeTermModel.fin1
  FiniteThreeTermModel.fin2 FiniteThreeTermModel.proj0 FiniteThreeTermModel.proj1
  FiniteThreeTermModel.proj2

section Construction
variable [IsDedekindDomain R]
  (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hd : d1 ∘ₗ d0 = 0)

/-- Finite H0, H1 and H2 and torsion-free H0 suffice. The proof lifts finite
presentations of the original cohomology modules; it assumes no final model map. -/
theorem exists_finiteThreeTermModel
    (h0fin : Module.Finite R (LinearMap.ker (cyclesBoundary d0 d1 hd)))
    (h0tf : Module.IsTorsionFree R (LinearMap.ker (cyclesBoundary d0 d1 hd)))
    (h1fin : Module.Finite R
      (LinearMap.ker d1 ⧸ LinearMap.range (cyclesBoundary d0 d1 hd)))
    (h2fin : Module.Finite R (C2 ⧸ LinearMap.range d1)) :
    Nonempty (FiniteThreeTermModel d0 d1 hd) := by
  obtain ⟨M⟩ := exists_finiteProjectiveModel h0fin h0tf h1fin
  letI := h2fin
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' R (C2 ⧸ LinearMap.range d1)
  obtain ⟨f2, hf2⟩ := Module.projective_lifting_property (LinearMap.range d1).mkQ π
    (Submodule.mkQ_surjective _)
  have hf2' : ∀ x, (Submodule.Quotient.mk (f2 x) : C2 ⧸ LinearMap.range d1) = π x :=
    fun x => congrArg (fun f => f x) hf2
  let Q := LinearMap.ker π
  haveI := projective_of_finite_torsionFree_dedekind (R := R) Q
  obtain ⟨σ, hσ⟩ := exists_lift_range d1 (f2 ∘ₗ Q.subtype) (fun q => by
    apply mem_range_of_mk_eq_zero
    change (Submodule.Quotient.mk (f2 q) : C2 ⧸ LinearMap.range d1) = 0
    rw [hf2']
    exact q.property)
  have hσ' : ∀ q, d1 (σ q) = f2 q := fun q => congrArg (fun f => f q) hσ
  let p0 : M.P0 →ₗ[R] (M.P1 × Q) := M.d.prod 0
  let p1 : (M.P1 × Q) →ₗ[R] (Fin m → R) := Q.subtype ∘ₗ LinearMap.snd R _ _
  have hp : p1 ∘ₗ p0 = 0 := by ext x; simp [p0, p1]
  let e : LinearMap.ker p1 ≃ₗ[R] M.P1 :=
    { toFun := fun x => x.val.1
      invFun := fun x => ⟨(x, 0), by simp [p1]⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have hq : x.val.2 = 0 := Subtype.ext x.property
          exact hq.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let v : TwoTermHom (P0 := M.P0) (P1 := LinearMap.ker p1)
      (Q0 := M.P0) (Q1 := M.P1) (cyclesBoundary p0 p1 hp) M.d :=
    { f0 := (LinearMap.id : M.P0 →ₗ[R] M.P0),
      f1 := (e.toLinearMap : LinearMap.ker p1 →ₗ[R] M.P1)
      comm := by ext x; rfl }
  have hv : IsQuasiIso v := isQuasiIso_of_bijective v
    (Function.bijective_id) e.bijective
  let f1 : (M.P1 × Q) →ₗ[R] C1 :=
    ((LinearMap.ker d1).subtype ∘ₗ M.toC.f1) ∘ₗ LinearMap.fst R _ _ +
      σ ∘ₗ LinearMap.snd R _ _
  let f : ThreeTermHom p0 p1 d0 d1 :=
    { f0 := M.toC.f0
      f1 := f1
      f2 := f2
      comm01 := by
        ext x
        change d0 (M.toC.f0 x) = (M.toC.f1 (M.d x) : C1) + σ 0
        rw [map_zero, add_zero]
        exact congrArg Subtype.val (M.toC.comm_apply x)
      comm12 := by
        apply LinearMap.ext
        intro x
        change d1 ((M.toC.f1 x.1 : C1) + σ x.2) = f2 x.2
        rw [map_add, (M.toC.f1 x.1).property, zero_add, hσ'] }
  have hcycles : f.cyclesHom hp hd = M.toC.comp v := by
    apply TwoTermHom.ext'
    · rfl
    · apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hq : x.val.2 = 0 := Subtype.ext x.property
      change (M.toC.f1 x.val.1 : C1) + σ x.val.2 = M.toC.f1 x.val.1
      rw [hq, map_zero, add_zero]
  have h2 : Function.Bijective f.H2map := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Submodule.Quotient.induction_on with | _ x =>
      rw [ThreeTermHom.H2map_mk, Submodule.Quotient.mk_eq_zero] at hx
      have hπx : π x = 0 := by
        rw [← hf2']
        exact (Submodule.Quotient.mk_eq_zero _).mpr hx
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨(0, ⟨x, hπx⟩), rfl⟩
    · intro y
      induction y using Submodule.Quotient.induction_on with | _ y =>
      obtain ⟨x, hx⟩ := hπ (Submodule.Quotient.mk y)
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [ThreeTermHom.H2map_mk]
      exact (hf2' x).trans hx
  refine ⟨{
    P0 := M.P0
    P1 := M.P1 × Q
    P2 := Fin m → R
    differential01 := p0
    differential12 := p1
    square_zero := hp
    toC := f
    quasiIso01 := ?_
    quasiIso2 := h2 }⟩
  rw [hcycles]
  exact M.quasiIso.comp hv

end Construction
end ArithCoh.Mumford.SurfaceFiniteModel
