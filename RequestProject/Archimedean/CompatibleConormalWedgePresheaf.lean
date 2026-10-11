import RequestProject.Archimedean.ConormalWedgeEquivalence
import RequestProject.Reuse.AnthropicPresheafExteriorPower

/-! Literal conormal wedge adjunction commutes with presheaf restrictions
when the conormal frame does. Quotient bases and splitting choices are used
only for componentwise bijectivity and need no compatibility hypothesis. -/

noncomputable section
open CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {C : Type*} [Category C] (R : Cᵒᵖ ⥤ CommRingCat.{u})
  (N M Q : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
  (f : N ⟶ M) (g : M ⟶ Q) (n : ℕ)
  (b : ∀ X : Cᵒᵖ, Module.Basis (Fin n) (R.obj X) (N.obj X))
  (hb : ∀ {X Y : Cᵒᵖ} (ρ : X ⟶ Y) (i : Fin n), N.map ρ (b X i) = b Y i)
  (hExact : ∀ X, Function.Exact (f.app X).hom (g.app X).hom)
  (hg : ∀ X, Function.Surjective (g.app X).hom)
  (q : ∀ X, Module.Basis (Fin 1) (R.obj X) (Q.obj X))
  (e : ∀ X, M.obj X ≃ₗ[R.obj X] (N.obj X) × (Q.obj X))
  (hf : ∀ X x, e X (f.app X x) = (x, 0))
  (he : ∀ X x, g.app X x = (e X x).2)

attribute [local irreducible] conormalWedgeEquiv

 def compatibleConormalWedgeComponent (X : Cᵒᵖ) :
    Q.obj X ≃ₗ[R.obj X] ExteriorAlgebra.exteriorPower (R.obj X) (n + 1) (M.obj X) :=
  conormalWedgeEquiv (R := R.obj X) (f.app X).hom (b X) (g.app X).hom
    (hExact X) (hg X) (q X) (e X) (hf X) (he X)

 theorem compatibleConormalWedgeComponent_lift (X : Cᵒᵖ) (m : M.obj X) :
    compatibleConormalWedgeComponent R N M Q f g n b hExact hg q e hf he X
      (g.app X m) = exteriorPower.ιMulti (R.obj X) (n + 1)
        (Fin.snoc (fun j => f.app X (b X j)) m) :=
  conormalWedgeEquiv_apply (R := R.obj X) (f.app X).hom (b X) (g.app X).hom
    (hExact X) (hg X) (q X) (e X) (hf X) (he X) m

attribute [local irreducible] compatibleConormalWedgeComponent

 def compatibleConormalWedgePresheafIso :
    Q ≅ PresheafOfModules.exteriorPower (n + 1) M := by
  refine PresheafOfModules.isoMk
    (fun X => (compatibleConormalWedgeComponent R N M Q f g n b
      hExact hg q e hf he X).toModuleIso) ?_
  intro X Y ρ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change compatibleConormalWedgeComponent R N M Q f g n b hExact hg q e hf he Y
    (Q.map ρ x) = (PresheafOfModules.exteriorPower (n + 1) M).map ρ
      (compatibleConormalWedgeComponent R N M Q f g n b hExact hg q e hf he X x)
  obtain ⟨m, rfl⟩ := hg X x
  have hn : Q.map ρ ((g.app X).hom m) = (g.app Y).hom (M.map ρ m) :=
    (PresheafOfModules.naturality_apply g ρ m).symm
  rw [hn, compatibleConormalWedgeComponent_lift, compatibleConormalWedgeComponent_lift,
    PresheafOfModules.exteriorPower_map_ιMulti]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
  · simp only [Fin.snoc_castSucc]
    exact ((congrArg (fun v => f.app Y v) (hb ρ k)).symm.trans
      (PresheafOfModules.naturality_apply f ρ (b X k)))

 theorem compatibleConormalWedgePresheafIso_lift (X : Cᵒᵖ) (m : M.obj X) :
    (compatibleConormalWedgePresheafIso R N M Q f g n b hb hExact hg q e hf he).hom.app X
      (g.app X m) = exteriorPower.ιMulti (R.obj X) (n + 1)
        (Fin.snoc (fun j => f.app X (b X j)) m) :=
  compatibleConormalWedgeComponent_lift R N M Q f g n b hExact hg q e hf he X m

end ArithCoh.Archimedean
