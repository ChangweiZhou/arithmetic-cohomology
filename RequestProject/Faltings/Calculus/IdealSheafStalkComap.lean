module

public import RequestProject.Faltings.Calculus.IdealSheafAffinePullbackKernel
public import RequestProject.Faltings.Calculus.ClosedImmersionAffineOpenStalkKernel

/-! Original ideal-sheaf pullback and native stalk extension on an affine source. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.Calculus

/-- The germ of the pulled-back ideal is the image under the original
stalk map of its original target germ ideal. The target need not be affine. -/
theorem idealSheaf_comap_germ_on_affineSource
    {X Y : Scheme} [IsAffine X] (f : X ⟶ Y) [IsAffineHom f]
    (I : Y.IdealSheafData) (x : X)
    (U : Y.Opens) (hU : IsAffineOpen U) (hx : f x ∈ U) :
    ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      ((I.ideal ⟨U, hU⟩).map (Y.presheaf.germ U (f x) hx).hom).map
        (f.stalkMap x).hom := by
  let V : X.affineOpens := ⟨f ⁻¹ᵁ U, hU.preimage f⟩
  have hnat : (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.comp (f.app U).hom =
      (f.stalkMap x).hom.comp (Y.presheaf.germ U (f x) hx).hom := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply f U x hx a).symm
  have hres : (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom.comp
      (X.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)).op).hom =
      (X.presheaf.germ ⊤ x trivial).hom := by
    ext a
    exact X.presheaf.germ_res_apply
      (homOfLE (show f ⁻¹ᵁ U ≤ (⊤ : X.Opens) from le_top)) x hx a
  calc
    ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      ((I.comap f).ideal V).map (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom := by
        rw [← (I.comap f).map_ideal
          (U := V) (V := ⟨⊤, isAffineOpen_top X⟩)
          (show V.1 ≤ (⊤ : X.Opens) from le_top)]
        rw [Ideal.map_map]
        exact congrArg (fun φ : Γ(X, ⊤) →+* X.presheaf.stalk x =>
          ((I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map φ) hres.symm
    _ = ((I.ideal ⟨U, hU⟩).map (f.app U).hom).map
        (X.presheaf.germ (f ⁻¹ᵁ U) x hx).hom := by
      rw [idealSheaf_comap_ideal_on_affinePreimage f I U hU]
    _ = ((I.ideal ⟨U, hU⟩).map (Y.presheaf.germ U (f x) hx).hom).map
        (f.stalkMap x).hom := by rw [Ideal.map_map, Ideal.map_map, hnat]

/-- Transport the actual closed-immersion stalk kernel along a proved
point equality, with no new choice of local ideal. -/
theorem closedImmersion_stalkKernel_germ_at_equal_point
    {Z Y : Scheme} (i : Z ⟶ Y) [IsClosedImmersion i]
    (z : Z) (y : Y) (h : i z = y)
    (U : Y.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) :
    (h ▸ RingHom.ker (i.stalkMap z).hom) =
      (i.ker.ideal ⟨U, hU⟩).map (Y.presheaf.germ U y hy).hom := by
  subst y
  exact closedImmersion_stalkMap_kernel_idealOn_affineOpen i U hU z hy

/-- The actual pulled-back ideal germ is the image of the native
closed-immersion stalk kernel at the same geometric point. -/
theorem closedImmersion_comap_germ_eq_stalkKernel_image
    {X Y Z : Scheme} [IsAffine X]
    (f : X ⟶ Y) [IsAffineHom f] (i : Z ⟶ Y) [IsClosedImmersion i]
    (x : X) (z : Z) (h : i z = f x) :
    ((i.ker.comap f).ideal ⟨⊤, isAffineOpen_top X⟩).map
        (X.presheaf.germ ⊤ x trivial).hom =
      (h ▸ RingHom.ker (i.stalkMap z).hom).map (f.stalkMap x).hom := by
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : Y.Opens) from trivial)
  rw [idealSheaf_comap_germ_on_affineSource f i.ker x U hU hx,
    closedImmersion_stalkKernel_germ_at_equal_point i z (f x) h U hU hx]

end ArithCoh.Faltings.Calculus
