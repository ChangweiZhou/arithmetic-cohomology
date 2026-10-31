module

public import RequestProject.SerreLambda.TwoTermCochainMapsCore
public import RequestProject.SerreLambda.TwoTermCochainMaps

/-! Recover the existing kernel/cokernel interface from an actual map of the
original two-term complexes. The degree-one quotient retains all torsion. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace ArithCoh.SerreLambda

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The two literal components of the original categorical chain map. -/
def twoTermHomOfCochainMap (f : twoTermCochain dP ⟶ twoTermCochain dQ) :
    TwoTermHom dP dQ where
  f0 := (f.f 0).hom
  f1 := (f.f 1).hom
  comm := by
    have h := congrArg (fun g => g.hom) (f.comm 0 1)
    simpa only [twoTermCochain_d_zero, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom] using h

@[simp] theorem twoTermHomOfCochainMap_map (f : TwoTermHom dP dQ) :
    twoTermHomOfCochainMap (twoTermCochainMap f) = f := by
  apply TwoTermHom.ext' <;> rfl

@[simp] theorem twoTermCochainMap_extract (f : twoTermCochain dP ⟶ twoTermCochain dQ) :
    twoTermCochainMap (twoTermHomOfCochainMap f) = f := by
  apply HomologicalComplex.hom_ext
  intro k
  rcases k with _ | _ | k
  · rfl
  · rfl
  · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

/-- Categorical quasi-isomorphism detects exactly the original bijective
kernel and full-cokernel maps. -/
theorem twoTermCochainMap_quasiIso_iff (f : TwoTermHom dP dQ) :
    QuasiIso (twoTermCochainMap f) ↔ IsQuasiIso f := by
  constructor
  · intro hf
    letI := hf
    have h0 : QuasiIsoAt (twoTermCochainMap f) 0 := inferInstance
    have h1 : QuasiIsoAt (twoTermCochainMap f) 1 := inferInstance
    rw [CochainComplex.quasiIsoAt₀_iff, (twoTermCochainH0MapData f).quasiIso_iff] at h0
    rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp),
      (twoTermCochainH1MapData f).quasiIso_iff] at h1
    exact ⟨(ConcreteCategory.isIso_iff_bijective _).1 h0,
      (ConcreteCategory.isIso_iff_bijective _).1 h1⟩
  · exact twoTermCochainMap_quasiIso f

theorem twoTermHomOfCochainMap_isQuasiIso
    (f : twoTermCochain dP ⟶ twoTermCochain dQ) (hf : QuasiIso f) :
    IsQuasiIso (twoTermHomOfCochainMap f) := by
  apply (twoTermCochainMap_quasiIso_iff _).1
  simpa only [twoTermCochainMap_extract] using hf

end ArithCoh.SerreLambda

