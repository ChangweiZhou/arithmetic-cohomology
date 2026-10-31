module

public import RequestProject.DRR.InsertionMaps.ExtensionModelQuasiIsoCore
public import RequestProject.DRR.InsertionMaps.ExactTwoTermConnectingCore
public import RequestProject.DRR.InsertionMaps.AmbientExactTwoTermMapsCore

/-! Source-only recovery candidate; uncompiled. Original proof bodies are retained with narrow
imports. The full geometric receiver and determinant coherence are not claimed by this cut. -/

/-!
# Actual finite insertion sequence and its connecting class

The compatible middle model fits into a degreewise short exact sequence with
the original finite kernel model and the quotient cycles in degree zero.
Its augmentation commutes with both original ambient maps. The off-diagonal
block computes the actual snake connecting map in the full integral cokernel.
-/

@[expose] public section
noncomputable section
universe u

namespace ArithCoh.DRR.InsertionMaps.ExtensionModel

variable {R : Type u} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]

/-- The chosen ambient lift computes the canonical snake connecting map. -/
theorem connecting_eq_ambientExtension (q : TwoTermH0 dC) :
    E.connecting q = (Submodule.Quotient.mk (ambientExtension E q) : TwoTermH1 dA) := by
  exact SnakeLemma.δ'_eq dA dB dC E.row0.i E.row0.q E.row0.exact E.row1.i E.row1.q
    E.row1.exact E.square_i E.square_q (LinearMap.ker dC).subtype
    (LinearMap.exact_subtype_ker_map dC) (LinearMap.range dA).mkQ
    (LinearMap.exact_map_mkQ_range dA) E.row0.surjective E.row1.injective q
    (cycleLift E q) (cycleLift_quotient E q) (ambientExtension E q)
    (ambientExtension_image E q)

/-- The finite block retains exactly the actual integral connecting class. -/
theorem finiteExtension_connecting (q : TwoTermH0 dC) :
    M.H1_equiv (Submodule.Quotient.mk (finiteExtension E M q)) = E.connecting q := by
  rw [finiteExtension_class, connecting_eq_ambientExtension]

/-- The quotient complex has the actual cycles in degree zero. -/
def quotientDifferential : TwoTermH0 dC →ₗ[R] PUnit.{u + 1} := 0

/-- An actual split row on terms; the differential still retains the extension. -/
def finiteRow0 : ExactRow R M.P0 (M.P0 × TwoTermH0 dC) (TwoTermH0 dC) where
  i := LinearMap.inl R M.P0 (TwoTermH0 dC)
  q := LinearMap.snd R M.P0 (TwoTermH0 dC)
  injective := by intro a b h; exact congrArg Prod.fst h
  surjective := by intro q; exact ⟨(0,q),rfl⟩
  exact := by
    rintro ⟨a,q⟩
    change q = 0 ↔ ∃ x, (x,0) = (a,q)
    constructor
    · intro h; subst q; exact ⟨a,rfl⟩
    · rintro ⟨x,h⟩; exact (congrArg Prod.snd h).symm

/-- Identity in degree one and the genuine zero quotient term. -/
def finiteRow1 : ExactRow R M.P1 M.P1 PUnit.{u + 1} where
  i := LinearMap.id
  q := 0
  injective := Function.injective_id
  surjective := by intro q; exact ⟨0,Subsingleton.elim _ _⟩
  exact := by
    intro a
    constructor
    · intro _; exact ⟨a,rfl⟩
    · intro _; rfl

/-- The actual finite short exact sequence has the retained off-diagonal block. -/
def finiteSequence : ExactTwoTerm M.d (differential E M) (quotientDifferential (dC := dC)) where
  row0 := finiteRow0 (dC := dC) M
  row1 := finiteRow1 M
  square_i := by
    apply LinearMap.ext
    intro a
    change M.d a = M.d a + finiteExtension E M 0
    rw [map_zero, add_zero]
  square_q := by apply LinearMap.ext; intro z; rfl

/-- Actual finite kernel injection. -/
def finiteInjection : TwoTermHom M.d (differential E M) where
  f0 := (finiteSequence E M).row0.i
  f1 := (finiteSequence E M).row1.i
  comm := (finiteSequence E M).square_i.symm

/-- Actual finite quotient projection. -/
def finiteProjection : TwoTermHom (differential E M) (quotientDifferential (dC := dC)) where
  f0 := (finiteSequence E M).row0.q
  f1 := (finiteSequence E M).row1.q
  comm := (finiteSequence E M).square_q.symm

/-- The augmentation of the quotient is the actual cycle inclusion. -/
def quotientToAmbient : TwoTermHom (quotientDifferential (dC := dC)) dC where
  f0 := (LinearMap.ker dC).subtype
  f1 := 0
  comm := by apply LinearMap.ext; intro q; exact q.2

/-- The kernel augmentation triangle commutes strictly on original ambient maps. -/
theorem augmentation_injection :
    (toMiddle E M).comp (finiteInjection E M) = (ambientInjection E).comp M.toC := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro a
    change E.row0.i (M.toC.f0 a) + adjustedLift E M 0 = E.row0.i (M.toC.f0 a)
    rw [map_zero, add_zero]
  · rfl

/-- The quotient augmentation triangle commutes strictly, including degree one. -/
theorem augmentation_projection :
    (quotientToAmbient (dC := dC)).comp (finiteProjection E M) =
      (ambientProjection E).comp (toMiddle E M) := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    rintro ⟨a,q⟩
    exact (toMiddle_quotient E M a q).symm
  · apply LinearMap.ext
    intro w
    change 0 = E.row1.q (E.row1.i (M.toC.f1 w))
    exact (E.row1.exact.apply_apply_eq_zero _).symm

/-- The finite snake connecting map is represented by the retained block. -/
theorem finiteSequence_connecting (q : TwoTermH0 (quotientDifferential (dC := dC))) :
    (finiteSequence E M).connecting q =
      (Submodule.Quotient.mk (finiteExtension E M q) : TwoTermH1 M.d) := by
  let F := finiteSequence E M
  exact SnakeLemma.δ'_eq M.d (differential E M) (quotientDifferential (dC := dC))
    F.row0.i F.row0.q F.row0.exact F.row1.i F.row1.q F.row1.exact
    F.square_i F.square_q (LinearMap.ker (quotientDifferential (dC := dC))).subtype
    (LinearMap.exact_subtype_ker_map _) (LinearMap.range M.d).mkQ
    (LinearMap.exact_map_mkQ_range M.d) F.row0.surjective F.row1.injective q
    (0,q) rfl (finiteExtension E M q) (by
      change finiteExtension E M q = M.d 0 + finiteExtension E M q
      rw [map_zero, zero_add])

/-- Compatibility of the two actual connecting homomorphisms in the full cokernel. -/
theorem connecting_square (q : TwoTermH0 (quotientDifferential (dC := dC))) :
    M.H1_equiv ((finiteSequence E M).connecting q) = E.connecting q := by
  rw [finiteSequence_connecting, finiteExtension_connecting]

end ArithCoh.DRR.InsertionMaps.ExtensionModel
