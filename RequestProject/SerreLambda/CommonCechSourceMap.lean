module

public import RequestProject.SerreLambda.CommonCechFiniteModel
public import RequestProject.SerreLambda.S3BSerreCechTotal

/-! The actual line-sheaf morphism induces an actual map of the two fixed
ambient Čech smart truncations. The degree-one term is the original cycle
submodule, and no map is reconstructed from cohomology groups. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) {L L' L'' : C.X.Modules}

/-- Actual source functoriality on zero-cochains and the full cycle term. -/
def commonCechTruncationMap (f : L ⟶ L') :
    TwoTermHom (commonCechTruncation C L) (commonCechTruncation C L') where
  f0 := moduleCechLinearMap ((Scheme.Modules.pushforward C.embedding).map f) 0
  f1 := (moduleCechLinearMap ((Scheme.Modules.pushforward C.embedding).map f) 1).restrict
    (fun x hx => by
      change _ = 0 at hx ⊢
      rw [← moduleCechLinearMap_d ((Scheme.Modules.pushforward C.embedding).map f) 1,
        hx, map_zero])
  comm := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (moduleCechLinearMap_d ((Scheme.Modules.pushforward C.embedding).map f) 0 x).symm

/-- Identity is the literal identity on both unchanged Čech terms. -/
theorem commonCechTruncationMap_id :
    commonCechTruncationMap C (𝟙 L) = TwoTermHom.id (commonCechTruncation C L) := by
  apply TwoTermHom.ext'
  · ext x I
    simp [commonCechTruncationMap, moduleCechLinearMap_apply]
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext I
    simp [commonCechTruncationMap, moduleCechLinearMap_apply]

/-- The actual maps compose before passing to any homology or determinant. -/
theorem commonCechTruncationMap_comp (f : L ⟶ L') (g : L' ⟶ L'') :
    commonCechTruncationMap C (f ≫ g) =
      (commonCechTruncationMap C g).comp (commonCechTruncationMap C f) := by
  apply TwoTermHom.ext'
  · ext x I
    rfl
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    ext I
    rfl

/-- An actual line-sheaf isomorphism gives a genuine two-sided equivalence
of the original smart truncations. -/
def commonCechTruncationIso (e : L ≅ L') :
    TwoTermHomotopyEquiv (commonCechTruncation C L) (commonCechTruncation C L') where
  hom := commonCechTruncationMap C e.hom
  inv := commonCechTruncationMap C e.inv
  homInvId := by
    rw [← commonCechTruncationMap_comp, e.hom_inv_id, commonCechTruncationMap_id]
    exact TwoTermHomotopy.refl _
  invHomId := by
    rw [← commonCechTruncationMap_comp, e.inv_hom_id, commonCechTruncationMap_id]
    exact TwoTermHomotopy.refl _

/-- Quasi-isomorphism follows from the actual inverse sheaf map, including
bijectivity of the original full cokernel. -/
theorem commonCechTruncationMap_isQuasiIso (e : L ≅ L') :
    IsQuasiIso (commonCechTruncationMap C e.hom) :=
  (commonCechTruncationIso C e).isQuasiIso

end ArithCoh.SerreLambda
