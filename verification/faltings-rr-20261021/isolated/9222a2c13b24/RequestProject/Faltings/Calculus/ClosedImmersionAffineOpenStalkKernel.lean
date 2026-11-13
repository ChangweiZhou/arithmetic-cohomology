module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.ClosedImmersionStalkKernel

/-! Native stalk kernels on actual affine neighborhoods of a possibly
nonaffine scheme. This supplies the surface side of the original vertical
RR stalk-comap comparison, without assuming the whole surface affine. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.Calculus

/-- Localize on an actual affine open of the original target. The stalk
map and both germ maps remain those of the original schemes. -/
theorem closedImmersion_stalkMap_kernel_on_affineOpen
    {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f]
    (U : Y.Opens) (hU : IsAffineOpen U) (x : X) (hx : f x ∈ U) :
    RingHom.ker (f.stalkMap x).hom =
      (RingHom.ker (f.app U).hom).map (Y.presheaf.germ U (f x) hx).hom := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  letI := Y.presheaf.algebra_section_stalk ⟨f x, hx⟩
  letI := X.presheaf.algebra_section_stalk
    ⟨x, (show x ∈ f ⁻¹ᵁ U from hx)⟩
  let p := hU.primeIdealOf ⟨f x, hx⟩
  let q := hV.primeIdealOf ⟨x, hx⟩
  letI := hU.isLocalization_stalk ⟨f x, hx⟩
  letI := hV.isLocalization_stalk ⟨x, hx⟩
  have hp : q.comap (f.app U).hom = p := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.comap_primeIdealOf_appLE (f := f)
        U hU (f ⁻¹ᵁ U) hV le_rfl hx)
  apply surjective_localized_kernel p.asIdeal.primeCompl q.asIdeal.primeCompl
    (f.app U).hom (f.app_surjective U hU) (f.stalkMap x).hom
  · ext a
    change (f.stalkMap x).hom ((Y.presheaf.germ U (f x) hx).hom a) =
      (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom ((f.app U).hom a)
    exact Scheme.Hom.germ_stalkMap_apply f U x hx a
  · intro a
    change (f.app U).hom a ∉ q.asIdeal ↔ a ∉ p.asIdeal
    rw [← hp]
    rfl

/-- The same native stalk kernel is the germ image of the actual kernel
ideal sheaf on any genuine affine neighborhood. -/
theorem closedImmersion_stalkMap_kernel_idealOn_affineOpen
    {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f]
    (U : Y.Opens) (hU : IsAffineOpen U) (x : X) (hx : f x ∈ U) :
    RingHom.ker (f.stalkMap x).hom =
      (f.ker.ideal ⟨U, hU⟩).map (Y.presheaf.germ U (f x) hx).hom := by
  rw [closedImmersion_stalkMap_kernel_on_affineOpen f U hU x hx,
    Scheme.Hom.ker_apply]

end ArithCoh.Faltings.Calculus

