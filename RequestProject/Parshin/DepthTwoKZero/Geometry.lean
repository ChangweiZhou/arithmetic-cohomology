import RequestProject.Parshin.DepthTwoKZero.Counts
import RequestProject.Parshin.DepthTwoKZero.FiniteFacts
import RequestProject.Parshin.DepthTwoKZero.ThetaBridge
import RequestProject.Parshin.DepthTwoPacket.Geometry
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model

/-- Only PRINCIPAL target elliptic subvarieties are assigned a line in the
63-element table. Higher-degree target elliptic subvarieties can be infinite
in number and need not belong to this finite list. The geometric polarized
realization and pullback identification remain explicit inputs. -/
structure EllipticRealization (p : Index) (F : Type*) where
 targetDegree : F → ℕ
 principalLine : {f // targetDegree f=1} → Line
 pullback : ∀ f, 4*sourceDegree (principalLine f)=meetCount p (principalLine f)
 line_injective : Function.Injective principalLine
 principal_complete : ∀ l, principal p l → ∃ f, principalLine f=l

theorem principal_direction {p : Index} {F : Type*} (G : EllipticRealization p F)
 (f : {f // G.targetDegree f=1}) : principal p (G.principalLine f) := (G.pullback f).symm

noncomputable def principalEquiv {p : Index} {F : Type*} (G : EllipticRealization p F) :
 {f // G.targetDegree f=1} ≃ {l // principal p l} :=
 Equiv.ofBijective (fun f => ⟨G.principalLine f,principal_direction G f⟩) (by
  constructor
  · intro x y h; exact G.line_injective (congrArg Subtype.val h)
  · intro l
    obtain ⟨f,hf⟩ := G.principal_complete l.val l.property
    exact ⟨f,Subtype.ext hf⟩)

theorem principal_factor_card {p : Index} {F : Type*} (G : EllipticRealization p F) :
 Nat.card {f // G.targetDegree f=1}=factorCount p := by
 rw [Nat.card_congr (principalEquiv G),Nat.card_eq_fintype_card,Fintype.card_subtype]
 rfl

theorem zero_count_iff_no_principal {p : Index} {F : Type*} (G : EllipticRealization p F) :
 factorCount p=0 ↔ ∀ f, G.targetDegree f≠1 := by
 constructor
 · intro h f hf
   have hp := principal_direction G ⟨f,hf⟩
   have he : G.principalLine ⟨f,hf⟩∈Finset.univ.filter (principal p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩
   have hempty := Finset.card_eq_zero.mp h
   change G.principalLine ⟨f,hf⟩∈principalLines p at he
   rw [hempty] at he
   exact Finset.notMem_empty _ he
 · intro h
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro l hl
   obtain ⟨f,_⟩ := G.principal_complete l (Finset.mem_filter.mp hl).2
   exact h f.val f.property

theorem explicit_nonprincipal {F : Type*} (G : EllipticRealization 0 F) :
 ∀ f, G.targetDegree f≠1 := (zero_count_iff_no_principal G).mp explicit_no_principal

/-- The same position-zero subgroup is used at k=0 and all four old cusps.
The geometric realizations of those fibres remain explicit inputs. -/
theorem same_kernel_zero_and_cusps {F : Type*} {Fc : Fin 4 → Type*}
 (G : EllipticRealization 0 F)
 (Gc : ∀ c, DepthTwoPacket.Geometry.CuspGeometry (spanSet 0) (Fc c)) :
 (∀ f, G.targetDegree f≠1) ∧ (∀ c f, (Gc c).targetDegree f≠1) := by
 refine ⟨explicit_nonprincipal G,?_⟩
 intro c f
 exact DepthTwoPacket.Geometry.every_target_elliptic_nonprincipal
  (certified_member 0) (Gc c) f

end ArithCoh.Parshin.DepthTwoKZero
