import RequestProject.Mumford.NodeCotangentDefect
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardFittingBridge
variable {R : Type*} [CommRing R]

/-- Explicit standard self-action avoids searching through the node's scalar towers. -/
instance nodeSelfAction (s : R) : MulAction (Mumford.NodeRing R s) (Mumford.NodeRing R s) :=
  Monoid.toMulAction (Mumford.NodeRing R s)
instance nodeSelfModule (s : R) : Module (Mumford.NodeRing R s) (Mumford.NodeRing R s) :=
  Semiring.toModule

/-- The actual canonical cotangent cokernel of the existing polynomial node,
restricted to the base ring, for any nonzerodivisor parameter s. This is not
an identification with a completed geometric chart. -/
def cotangentCokernelEquiv (s : R) (hs : ∀ r : R, s * r = 0 → r = 0) :
    (Mumford.NodeOmega R s⧸LinearMap.range (Mumford.nodeCanonicalMap R s))≃ₗ[R]
      (R⧸Ideal.span {s}) :=
  ((Mumford.nodeDefectEquiv hs).restrictScalars R).trans
    (Mumford.nodeResidueEquiv R s).toLinearEquiv
end ArithCoh.Parshin.PicardFittingBridge
