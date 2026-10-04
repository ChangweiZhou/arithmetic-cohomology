module

public import RequestProject.SerreLambda.ExtGlobalChartRestrictionGenerators
public import RequestProject.SerreLambda.ExtGlobalConormalRestriction
public import RequestProject.SerreLambda.ExtAffineRestrictionGenerators

/-! Restriction for the existing global conormal charts. The independent
source-ring map is compared on the original geometric unit generators. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

/-- Detect a chart square on actual double-unit generators, keeping all
sheaf maps and isomorphisms abstract throughout the element calculation. -/
theorem pullbackChartSquare_of_generators {B : CommRingCat.{0}}
    {P Q : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ Spec B) (K : ModuleCat.{0} B)
    (FU : Q.Modules) (FV T : P.Modules)
    (e : FU ≅ (Scheme.Modules.pullback g).obj (tilde K))
    (d : (Scheme.Modules.pullback f).obj FU ≅ FV) (c : FV ≅ T)
    (δ : (Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback g).obj (tilde K)) ⟶ T)
    (A : Type) (j : A → K) (hj : Function.Surjective j)
    (z : A → Γ(FU, ⊤)) (w : A → Γ(FV, ⊤)) (v : A → Γ(T, ⊤))
    (he : ∀ x, e.hom.app ⊤ (z x) =
      conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x)))
    (hd : ∀ x, d.hom.app ⊤ (conormalTopUnit f FU (z x)) = w x)
    (hc : ∀ x, c.hom.app ⊤ (w x) = v x)
    (hδ : ∀ x, δ.app ⊤
      (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
        (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x)))) = v x) :
    (Scheme.Modules.pullback f).map e.hom ≫ δ = d.hom ≫ c.hom := by
  have hm : δ = (Scheme.Modules.pullback f).map e.inv ≫ d.hom ≫ c.hom := by
    apply conormalCompositeUnit_hom_ext (B := B) (P := P) (Q := Q) f g K
    ext y
    obtain ⟨x, rfl⟩ := hj y
    have heinv := congrArg (e.inv.app ⊤) (he x)
    have hecancel := ConcreteCategory.congr_hom
      (congrArg (fun k : FU ⟶ FU => k.app ⊤) e.hom_inv_id) (z x)
    change e.inv.app ⊤ (e.hom.app ⊤ (z x)) = z x at hecancel
    have hz : e.inv.app ⊤
        (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x))) = z x :=
      heinv.symm.trans hecancel
    have hn := ConcreteCategory.congr_hom
      (conormalTopUnit_naturality (P := P) (Q := Q) f
        (M := (Scheme.Modules.pullback g).obj (tilde K)) (N := FU) e.inv)
      (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x)))
    change ((Scheme.Modules.pullback f).map e.inv).app ⊤
        (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
          (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x)))) =
      conormalTopUnit f FU
        (e.inv.app ⊤ (conormalTopUnit g (tilde K)
          ((tilde.isoTop (R := B) K).hom (j x)))) at hn
    change δ.app ⊤
        (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
          (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x)))) =
      c.hom.app ⊤ (d.hom.app ⊤ (((Scheme.Modules.pullback f).map e.inv).app ⊤
        (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
          (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom (j x))))))
    have hr := (congrArg (fun s => c.hom.app ⊤ (d.hom.app ⊤ s)) hn).trans
      ((congrArg (fun s => c.hom.app ⊤ (d.hom.app ⊤ (conormalTopUnit f FU s))) hz).trans
        ((congrArg (c.hom.app ⊤) (hd x)).trans (hc x)))
    exact (hδ x).trans hr.symm
  rw [hm, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Actual restriction carries an ideal class to the class of the
restricted ideal element. -/
theorem immersionConormalRestriction_toCotangent {X Y : Scheme.{0}}
    (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U) (x : RingHom.ker (i.app U).hom) :
    immersionConormalRestriction i h ((RingHom.ker (i.app U).hom).toCotangent x) =
      (RingHom.ker (i.app V).hom).toCotangent (idealKernelCoeffMap i h x) := rfl

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U V : Y.Opens} (h : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The original class sections commute with the actual affine pullback
restriction comparison, in the existing affine section coordinates. -/
theorem conormalClassSection_chart_restriction (x : RingHom.ker (i.app U).hom) :
    (affineSpecPullbackRestrictionIso (immersionConormalSheaf i)
      (hU.preimage i) (hV.preimage i) (i.preimage_mono h)).hom.app ⊤
      (conormalTopUnit (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))
        ((immersionConormalSheaf i).restrict (hU.preimage i).fromSpec)
        ((affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
          (hU.preimage i)).inv (immersionConormalClassSection i U x))) =
    (affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ V)
      (hV.preimage i)).inv
      (immersionConormalClassSection i V (idealKernelCoeffMap i h x)) := by
  exact (affineSpecPullbackUnit_generator (immersionConormalSheaf i)
    (hU.preimage i) (hV.preimage i) (i.preimage_mono h)
    (immersionConormalClassSection i U x)).trans
      (congrArg ((affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ V)
        (hV.preimage i)).inv) (immersionConormalClassSection_restriction i h x).symm)

end ArithCoh.SerreLambda
