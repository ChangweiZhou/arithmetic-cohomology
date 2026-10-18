import RequestProject.RelativeCanonical.GeometricComplexPointSection

/-! The actual point-pullback image of a local section is semilinear for
literal structure-sheaf evaluation at the original complex point. This is
the scalar normalization needed to compare the original dual sheaf with
the linear dual of the original point fibre. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (hp : Set.range p ⊆ (U : Set X))

/-- The scalar in the genuine pullback is the original scheme evaluation,
with the canonical Spec/Gamma scalar identification. -/
theorem geometricComplexPointSection_smul (a : Γ(X, U)) (s : Γ(F, U)) :
    geometricComplexPointSection F p U hp (a • s) =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (p.appLE U ⊤ (fun x _ => hp ⟨x, rfl⟩) a) •
      geometricComplexPointSection F p U hp s := by
  let L := (Scheme.Modules.pullback p).obj F
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hp ⟨x, rfl⟩
  have hη : (show Γ(L, p ⁻¹ᵁ U) from η.app U (a • s)) =
      (p.app U a) • (show Γ(L, p ⁻¹ᵁ U) from η.app U s) :=
    η.app_smul a s
  change (show Γ(L, ⊤) from L.presheaf.map (homOfLE htop).op (η.app U (a • s))) =
    HSMul.hSMul (α := Γ(Spec (CommRingCat.of ℂ), ⊤)) (β := Γ(L, ⊤))
      ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
        ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
          (p.appLE U ⊤ htop a)))
      (L.presheaf.map (homOfLE htop).op (η.app U s))
  refine (congrArg (fun x : Γ(L, p ⁻¹ᵁ U) =>
    L.presheaf.map (homOfLE htop).op x) hη).trans ?_
  refine (L.map_smul (homOfLE htop) (p.app U a)
    (show Γ(L, p ⁻¹ᵁ U) from η.app U s)).trans ?_
  change HSMul.hSMul (α := Γ(Spec (CommRingCat.of ℂ), ⊤)) (β := Γ(L, ⊤))
    (p.appLE U ⊤ htop a) (L.presheaf.map (homOfLE htop).op (η.app U s)) = _
  rw [Iso.inv_hom_id_apply]

end ArithCoh.RelativeCanonical
