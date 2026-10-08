module

public import RequestProject.DRR.InsertionMaps.ExtensionLiftComparison

/-!
# Actual extension comparison after changing the finite kernel model

The original ambient sequence is fixed, but its finite kernel model need
not be. An actual kernel comparison over the ambient complex, including
its original augmentation homotopy, constructs a correction on quotient
cycles. The resulting middle comparison preserves the kernel and quotient
maps and has an explicitly constructed ambient augmentation homotopy.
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
  {E : ExactTwoTerm dA dB dC}
  {M P : FiniteProjectiveModel R dA}
  [Module.Projective R (TwoTermH0 dC)]
  (L : CompatibleLift E M) (T : CompatibleLift E P)
  (f : TwoTermHom M.d P.d) (H : TwoTermHomotopy (P.toC.comp f) M.toC)

namespace KernelComparison

/-- The corrected difference uses the original augmentation homotopy.
No compatibility of the finite block is assumed. -/
theorem correction_exists : ∃ u : TwoTermH0 dC →ₗ[R] P.P0,
    P.d ∘ₗ u = f.f1 ∘ₗ L.block - T.block ∧
      E.row0.i ∘ₗ P.toC.f0 ∘ₗ u =
        L.lift - T.lift + E.row0.i ∘ₗ H.h ∘ₗ L.block := by
  let r := L.lift - T.lift + E.row0.i ∘ₗ H.h ∘ₗ L.block
  obtain ⟨k,hk⟩ := exists_lift_range E.row0.i r (by
    intro q
    apply (E.row0.exact _).mp
    change E.row0.q (L.lift q - T.lift q + E.row0.i (H.h (L.block q))) = 0
    rw [map_add, map_sub,
      show E.row0.q (L.lift q) = q from LinearMap.congr_fun L.quotient q,
      show E.row0.q (T.lift q) = q from LinearMap.congr_fun T.quotient q,
      E.row0.exact.apply_apply_eq_zero, sub_self, add_zero])
  have hk' (q : TwoTermH0 dC) :
      E.row0.i (k q) = L.lift q - T.lift q + E.row0.i (H.h (L.block q)) :=
    LinearMap.congr_fun hk q
  have hd (q : TwoTermH0 dC) :
      dA (k q) = P.toC.f1 ((f.f1 ∘ₗ L.block - T.block) q) := by
    apply E.row1.injective
    rw [square_i_apply E, hk', map_add, map_sub, ← square_i_apply E]
    have hL := LinearMap.congr_fun L.square q
    have hT := LinearMap.congr_fun T.square q
    have hh := H.h1_apply (L.block q)
    change P.toC.f1 (f.f1 (L.block q)) - M.toC.f1 (L.block q) =
      dA (H.h (L.block q)) at hh
    change dB (L.lift q) = E.row1.i (M.toC.f1 (L.block q)) at hL
    change dB (T.lift q) = E.row1.i (P.toC.f1 (T.block q)) at hT
    rw [hL,hT,← map_sub,← map_add,← hh]
    congr 1
    change M.toC.f1 (L.block q) - P.toC.f1 (T.block q) +
      (P.toC.f1 (f.f1 (L.block q)) - M.toC.f1 (L.block q)) =
        P.toC.f1 (f.f1 (L.block q) - T.block q)
    rw [map_sub]
    abel
  obtain ⟨u,hu⟩ := exists_lift_range P.d (f.f1 ∘ₗ L.block - T.block) (by
    intro q
    apply mem_range_of_mk_eq_zero
    apply P.H1_equiv.injective
    rw [map_zero]
    change P.toC.H1map (Submodule.Quotient.mk ((f.f1 ∘ₗ L.block - T.block) q)) = 0
    rw [TwoTermHom.H1map_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨k q,hd q⟩)
  have hu' (q : TwoTermH0 dC) :
      P.d (u q) = f.f1 (L.block q) - T.block q := LinearMap.congr_fun hu q
  let z : TwoTermH0 dC →ₗ[R] TwoTermH0 dA :=
    (k - P.toC.f0 ∘ₗ u).codRestrict (LinearMap.ker dA) (by
      intro q
      change dA (k q - P.toC.f0 (u q)) = 0
      rw [map_sub,hd,P.toC.comm_apply,hu' q]
      simp)
  let v : TwoTermH0 dC →ₗ[R] P.P0 :=
    (LinearMap.ker P.d).subtype ∘ₗ P.H0_equiv.symm.toLinearMap ∘ₗ z
  have hvd (q : TwoTermH0 dC) : P.d (v q) = 0 := (P.H0_equiv.symm (z q)).2
  have hv (q : TwoTermH0 dC) : P.toC.f0 (v q) = k q - P.toC.f0 (u q) :=
    congrArg Subtype.val (P.H0_equiv.apply_symm_apply (z q))
  refine ⟨u+v,?_,?_⟩
  · ext q
    change P.d (u q + v q) = f.f1 (L.block q) - T.block q
    rw [map_add,hvd,add_zero]
    exact hu' q
  · ext q
    change E.row0.i (P.toC.f0 (u q + v q)) =
      L.lift q - T.lift q + E.row0.i (H.h (L.block q))
    rw [map_add,hv,add_sub_cancel]
    exact hk' q

/-- This correction is constructed over the original integral ring. -/
def correction : TwoTermH0 dC →ₗ[R] P.P0 :=
  Classical.choose (correction_exists L T f H)

theorem correction_d (q : TwoTermH0 dC) :
    P.d (correction L T f H q) = f.f1 (L.block q) - T.block q :=
  LinearMap.congr_fun (Classical.choose_spec (correction_exists L T f H)).1 q

theorem correction_ambient (q : TwoTermH0 dC) :
    E.row0.i (P.toC.f0 (correction L T f H q)) =
      L.lift q - T.lift q + E.row0.i (H.h (L.block q)) :=
  LinearMap.congr_fun (Classical.choose_spec (correction_exists L T f H)).2 q

/-- The actual comparison retains the full finite extension differential. -/
def comparison : TwoTermHom L.differential T.differential where
  f0 := ((f.f0 ∘ₗ LinearMap.fst R M.P0 (TwoTermH0 dC)) +
    (correction L T f H ∘ₗ LinearMap.snd R M.P0 (TwoTermH0 dC))).prod
      (LinearMap.snd R M.P0 (TwoTermH0 dC))
  f1 := f.f1
  comm := by
    apply LinearMap.ext
    rintro ⟨a,q⟩
    change P.d (f.f0 a + correction L T f H q) + T.block q =
      f.f1 (M.d a + L.block q)
    rw [map_add,f.comm_apply,correction_d,map_add]
    abel

@[simp] theorem comparison_apply (a : M.P0) (q : TwoTermH0 dC) :
    (comparison L T f H).f0 (a,q) = (f.f0 a + correction L T f H q,q) := rfl

/-- The same kernel comparison occurs in the actual injection square. -/
theorem comparison_injection (a : M.P0) :
    (comparison L T f H).f0 (a,0) = (f.f0 a,0) := by
  simp [comparison_apply]

/-- Quotient cycles are preserved literally, before taking cohomology. -/
theorem comparison_projection (a : M.P0) (q : TwoTermH0 dC) :
    ((comparison L T f H).f0 (a,q)).2 = q := rfl

/-- The ambient homotopy is the original kernel homotopy through its
original injection, not an assumed comparison of cohomology classes. -/
def augmentationHomotopy :
    TwoTermHomotopy (T.toMiddle.comp (comparison L T f H)) L.toMiddle where
  h := E.row0.i ∘ₗ H.h
  h0 := by
    apply LinearMap.ext
    rintro ⟨a,q⟩
    change (E.row0.i (P.toC.f0 (f.f0 a + correction L T f H q)) + T.lift q) -
      (E.row0.i (M.toC.f0 a) + L.lift q) = E.row0.i (H.h (M.d a + L.block q))
    rw [map_add,map_add,correction_ambient,map_add,map_add]
    have hh := H.h0_apply a
    change P.toC.f0 (f.f0 a) - M.toC.f0 a = H.h (M.d a) at hh
    rw [← hh,map_sub]
    abel
  h1 := by
    apply LinearMap.ext
    intro a
    change E.row1.i (P.toC.f1 (f.f1 a)) - E.row1.i (M.toC.f1 a) =
      dB (E.row0.i (H.h a))
    have hh := H.h1_apply a
    change P.toC.f1 (f.f1 a) - M.toC.f1 a = dA (H.h a) at hh
    rw [← map_sub,hh,← square_i_apply E]

variable [Subsingleton (TwoTermH1 dC)]

/-- The genuinely augmented extension comparison is a quasi-isomorphism
on the full integral kernel and cokernel, retaining torsion. -/
theorem comparison_isQuasiIso : IsQuasiIso (comparison L T f H) :=
  isQuasiIso_of_comp_homotopy L.toMiddle_isQuasiIso T.toMiddle_isQuasiIso _
    (augmentationHomotopy L T f H)

/-- Instantiate the kernel comparison from the original S4 producer. -/
def modelComparison : TwoTermHom L.differential T.differential :=
  comparison L T (projectiveModel_comparison M P) (projectiveModel_comparison_spec M P).some

theorem modelComparison_isQuasiIso : IsQuasiIso (modelComparison L T) :=
  comparison_isQuasiIso L T _ _

def modelAugmentationHomotopy :
    TwoTermHomotopy (T.toMiddle.comp (modelComparison L T)) L.toMiddle :=
  augmentationHomotopy L T _ _

end KernelComparison
end ArithCoh.DRR.InsertionMaps.ExtensionModel
