module

public import RequestProject.PNSerreDuality.S3BAffineDualRow
public import RequestProject.ClosedImmersion.PushforwardSections
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Off the actual inverse image, the source section module is zero. The
original omega-valued S3B Hom row therefore has zero homology in every degree. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
open ArithCoh.Projective ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {V : (space R N).Opens} (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

include hV a ha in
/-- Actual S3B row homology vanishes in every degree on an affine open whose
inverse image is empty. No regular equations or line frame are required. -/
theorem s3bAffineHomRow_eq_zero_of_preimage_eq_bot
    (hempty : i ⁻¹ᵁ V = ⊥) (q : ℕ)
    (z : (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology q) :
    z = 0 := by
  haveI : Subsingleton Γ(L, i ⁻¹ᵁ V) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp
      ((TopCat.Sheaf.isTerminalOfEqEmpty ⟨L.presheaf, L.isSheaf⟩ hempty).isZero)
  haveI : Subsingleton Γ((Scheme.Modules.pushforward i).obj L, V) :=
    (ArithCoh.ClosedImmersion.sectionsEquiv i L V).injective.subsingleton
  let M := ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L, V)
  have hid : 𝟙 M = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  let e := s3bAffineHomRowExtEquiv R N ((Scheme.Modules.pushforward i).obj L)
    V hV a ha q
  apply e.injective
  rw [map_zero]
  calc
    e z = (Ext.mk₀ (𝟙 M)).comp (e z) (zero_add q) := (Ext.mk₀_id_comp (e z)).symm
    _ = 0 := by rw [hid, Ext.mk₀_zero, Ext.zero_comp]

end ArithCoh.SerreLambda
