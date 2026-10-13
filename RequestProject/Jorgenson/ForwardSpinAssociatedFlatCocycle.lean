module

public import RequestProject.Jorgenson.ForwardSpinAssociatedFlatTransitions
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Tactic.Ring

/-!
# TRUE flat complex spin sign-line Čech cocycle on original elliptic base

Earlier source candidates provide ACTUAL ORIGINAL x/y/diagonal
two-sheet covering charts, genuine continuous associated spin-line
local frames, and continuous ±1 transition functions on each chart
overlap. It is not enough to assert the transition values are
±1: to construct a flat line bundle they must satisfy the
TRIPLE-OVERLAP Čech cocycle identity.

Here this identity is derived from the ORIGINAL geometric class
and its proved UNIQUE complex fibre coordinates. On a common
base point z of three genuine physical covering charts:

  F_i(z,1) = F_j(z,g_ij),
  F_j(z,g_ij) = F_k(z,g_jk*g_ij),
  F_i(z,1) = F_k(z,g_ik).

Fibrewise injectivity of the original quotient class at the chosen
third physical cover sheet implies

       g_ij(z)*g_jk(z) = g_ik(z).

No cocycle identity is supplied in a structure constructor.
This is an ORIGINAL-OBJECT mathematical producer of flat,
unitary (sign-valued) transition data on a genuine open cover
of C/(Z+tau Z). Continuous and locally constant transitions
give topological and holomorphic compatibility once the local
frames have been packaged as full homeomorphisms/diffeomorphisms.

Open: construct continuous INVERSE of each sign-line local
frame map and a Mathlib fibre/vector bundle instance, then
smooth/holomorphic associated sections and true closed dbar
operator/adjoint on that bundle. No Lean/Lake/CI; source candidate.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The common triple overlap of three actual ORIGINAL
complex-period spin covering base neighborhoods. -/
def originalSpinFrameTripleOverlap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj yk : OriginalSpinGeometricBase a b hb) :
    Set (OriginalSpinGeometricBase a b hb) :=
  originalSpinCoverFrameBase c a b hb yi ∩
    (originalSpinCoverFrameBase c a b hb yj ∩
      originalSpinCoverFrameBase c a b hb yk)

theorem originalSpinFrameTripleOverlap_open
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj yk : OriginalSpinGeometricBase a b hb) :
    IsOpen (originalSpinFrameTripleOverlap c a b hb yi yj yk) :=
  (originalSpinCoverFrameBase_open c a b hb yi).inter
    ((originalSpinCoverFrameBase_open c a b hb yj).inter
      (originalSpinCoverFrameBase_open c a b hb yk))

/-- The ACTUAL original spin sign transition functions obey
the triple-overlap cocycle, with NO abstract gluing premise.
The proof evaluates the three concrete original local frames
and cancels the proven injective physical-cover fibre class. -/
theorem originalSpinAssociatedTransition_cocycle
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (yi yj yk : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameTripleOverlap c a b hb yi yj yk}) :
    originalSpinFrameOverlapSign c a b hb yi yj
        ⟨z.val,⟨z.property.1,z.property.2.1⟩⟩ *
      originalSpinFrameOverlapSign c a b hb yj yk
        ⟨z.val,⟨z.property.2.1,z.property.2.2⟩⟩ =
      originalSpinFrameOverlapSign c a b hb yi yk
        ⟨z.val,⟨z.property.1,z.property.2.2⟩⟩ := by
  let zi : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb yi} :=
    ⟨z.val,z.property.1⟩
  let zj : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb yj} :=
    ⟨z.val,z.property.2.1⟩
  let zk : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinCoverFrameBase c a b hb yk} :=
    ⟨z.val,z.property.2.2⟩
  let zij : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yj} :=
    ⟨z.val,⟨z.property.1,z.property.2.1⟩⟩
  let zjk : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yj yk} :=
    ⟨z.val,⟨z.property.2.1,z.property.2.2⟩⟩
  let zik : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb yi yk} :=
    ⟨z.val,⟨z.property.1,z.property.2.2⟩⟩
  let gij : ℂ := originalSpinFrameOverlapSign c a b hb yi yj zij
  let gjk : ℂ := originalSpinFrameOverlapSign c a b hb yj yk zjk
  let gik : ℂ := originalSpinFrameOverlapSign c a b hb yi yk zik
  have hij := originalSpinAssociatedLocalFrame_transition
    c a b hb yi yj zij (1:ℂ)
  have hjk := originalSpinAssociatedLocalFrame_transition
    c a b hb yj yk zjk gij
  have hik := originalSpinAssociatedLocalFrame_transition
    c a b hb yi yk zik (1:ℂ)
  have hframe :
      originalSpinAssociatedLocalFrame c a b hb yk (zk,gjk*gij) =
      originalSpinAssociatedLocalFrame c a b hb yk (zk,gik) := by
    calc
      originalSpinAssociatedLocalFrame c a b hb yk (zk,gjk*gij) =
          originalSpinAssociatedLocalFrame c a b hb yj (zj,gij) :=
            hjk.symm
      _ = originalSpinAssociatedLocalFrame c a b hb yi (zi,1) := by
            simpa [gij] using hij.symm
      _ = originalSpinAssociatedLocalFrame c a b hb yk (zk,gik) := by
            simpa [gik] using hik
  have hcoords : gjk*gij = gik := by
    change originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb yk false zk)
        (gjk*gij) =
      originalSpinAssociatedClass c a b hb
      (originalSpinPhysicalLocalSheet c a b hb yk false zk)
        gik at hframe
    exact (originalSpinAssociatedClass_injective_at c a b hb
      (originalSpinPhysicalLocalSheet c a b hb yk false zk)) hframe
  simpa only [gij,gjk,gik,mul_comm] using hcoords

end ArithCoh.Jorgenson.ForwardFlatTorus
