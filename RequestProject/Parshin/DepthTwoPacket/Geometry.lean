import RequestProject.Parshin.DepthTwoPacket.Packet
import RequestProject.Parshin.DepthTwoPacket.Polarization
import RequestProject.Parshin.SwitchLineThickness.Score
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Geometry
open Model Polarization

/-- Concrete geometric bridge still to be instantiated for the actual cusp
ppav: source elliptic classification, polarizations, shared two-torsion,
and pullback of every target elliptic subvariety. -/
structure CuspGeometry (K : Finset V) (F : Type*) where
  direction : F → Direction
  torsion : F → Finset V
  degree : F → ℤ
  targetDegree : F → ℤ
  exponent : F → ℕ
  polarization : ∀ f,4*degree f=((K ∩ torsion f).card:ℤ)*targetDegree f
  power_two : ∀ f,((K ∩ torsion f).card:ℤ)=2^(exponent f)
  fixed_degree : ∀ f,direction f=.fixed → degree f=2
  fixed_torsion : ∀ f,direction f=.fixed → torsion f=Uset
  tail_degree : ∀ f,direction f=.tail → degree f=1
  tail_plane : F → Plane
  tail_torsion : ∀ f,direction f=.tail → torsion f=tailSet (tail_plane f)
  genusTwo_degree : ∀ f,direction f=.genusTwo → degree f=2
  common_two_torsion : ∀ f,direction f=.genusTwo →
    8 ≤ (K ∩ torsion f).card → 4 ≤ (K ∩ Uset).card
  mixed_degree : ∀ f m,direction f=.mixed m → degree f=CM.degree m.a m.b m.c m.d

def cuspModel {K : Finset V} {F : Type*} (hK : IntrinsicPacket K)
    (G : CuspGeometry K F) : CuspModel F where
  uIntersection := (K ∩ Uset).card
  uIntersection_eq := by exact_mod_cast hK.2.1
  direction := G.direction
  degree := G.degree
  intersection f := (K ∩ G.torsion f).card
  targetDegree := G.targetDegree
  exponent := G.exponent
  polarization := G.polarization
  power_two := G.power_two
  fixed_degree := G.fixed_degree
  fixed_intersection := by intro f hf; rw [G.fixed_torsion f hf]
  tail_degree := G.tail_degree
  tail_intersection := by
    intro f hf
    rw [G.tail_torsion f hf]
    exact_mod_cast hK.2.2 (G.tail_plane f)
  genusTwo_degree := G.genusTwo_degree
  genusTwo_gluing := by
    intro f hf hr
    have hh := G.common_two_torsion f hf (by exact_mod_cast hr)
    exact_mod_cast hh
  mixed_degree := G.mixed_degree

theorem every_target_elliptic_nonprincipal {K : Finset V} {F : Type*}
    (hK : IntrinsicPacket K) (G : CuspGeometry K F) :
    ∀ f, G.targetDegree f ≠ 1 := no_principal (cuspModel hK G)

/-- The SAME kernel is used at every cusp. This is not four independently
optimized choices, and does not assert a construction of a moduli cover. -/
theorem simultaneous_cusp_exclusion {F : Fin 4 → Type*}
    (G : ∀ p : Index, ∀ c : Fin 4, CuspGeometry (spanSet p) (F c)) :
    ∀ p c f, (G p c).targetDegree f ≠ 1 := by
  intro p c f
  exact every_target_elliptic_nonprincipal (certified_member p) (G p c) f

/-- Torelli, finite-etale globalization, stable extension and the
indecomposable-ppav criterion are not asserted by this algebraic theorem. -/
theorem compatible_choice {F : Fin 4 → Type*}
    (G : ∀ p : Index, ∀ c : Fin 4, CuspGeometry (spanSet p) (F c)) :
    ∃ K : Finset V, IntrinsicPacket K ∧
      ∀ c, ∃ M : CuspGeometry K (F c), ∀ f, M.targetDegree f ≠ 1 := by
  refine ⟨spanSet 0,certified_member 0,fun c => ⟨G 0 c,?_⟩⟩
  exact every_target_elliptic_nonprincipal (certified_member 0) (G 0 c)

/-- Zero old-cusp splitting changes the upper gate only. V, sigma,
excess, and the error terms remain in the account. -/
theorem zero_cusp_score_gate (T d H ell E V sigma err fieldErr : ℝ)
    (hT : T ≤ SwitchLineThickness.Score.ordinary H ell 0 V+err)
    (hd : 4*H-ell-2*E+3*sigma*H-fieldErr ≤ 3*d) :
    AbsoluteBudgetCorestriction.Budget.score T d ≤
      ell+2*E-4*V*H-3*sigma*H+err+fieldErr := by
  have hh := SwitchLineThickness.Score.thickness_gate T d H ell E 0 V sigma err fieldErr hT hd
  simpa [SwitchLineThickness.Score.bound] using hh

theorem petri_remainder (hyper d0 d1 cover : ℝ)
    (identity : hyper+d0+3*d1=3*cover) : hyper=3*cover-d0-3*d1 := by linarith
end ArithCoh.Parshin.DepthTwoPacket.Geometry
