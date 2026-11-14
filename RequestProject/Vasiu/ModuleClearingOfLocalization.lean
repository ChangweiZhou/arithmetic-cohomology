import RequestProject.Vasiu.ModuleOpenImmersionBasicOpenClearing

/-! # Recover actual numerators and power torsion from section localization -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

theorem HasBasicOpenClearing.of_localized_restrictions
    (h : ∀ b : Γ(X, U),
      letI : Module Γ(X, U) Γ(M, X.basicOpen b) :=
        Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le b)).op).hom
      IsLocalizedModule (Submonoid.powers b) (basicOpenSectionRestrictionLinear M b)) :
    HasBasicOpenClearing M U := by
  constructor
  · intro b x
    letI : Module Γ(X, U) Γ(M, X.basicOpen b) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le b)).op).hom
    letI := h b
    obtain ⟨⟨y, d⟩, hd⟩ := IsLocalizedModule.surj (Submonoid.powers b)
      (basicOpenSectionRestrictionLinear M b) x
    obtain ⟨n, hn⟩ := d.property
    change b ^ n = (d : Γ(X, U)) at hn
    change X.presheaf.map (homOfLE (X.basicOpen_le b)).op (d : Γ(X, U)) • x =
      M.presheaf.map (homOfLE (X.basicOpen_le b)).op y at hd
    rw [← hn, map_pow] at hd
    exact ⟨n, y, hd.symm⟩
  · intro b x hx
    letI : Module Γ(X, U) Γ(M, X.basicOpen b) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le b)).op).hom
    letI := h b
    have hz : basicOpenSectionRestrictionLinear M b x =
        basicOpenSectionRestrictionLinear M b 0 := by
      simpa only [map_zero] using hx
    obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq
      (S := Submonoid.powers b) (f := basicOpenSectionRestrictionLinear M b) hz
    obtain ⟨n, hn⟩ := d.property
    change b ^ n = (d : Γ(X, U)) at hn
    change (d : Γ(X, U)) • x = (d : Γ(X, U)) • (0 : Γ(M, U)) at hd
    rw [← hn, smul_zero] at hd
    exact ⟨n, hd⟩

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.HasBasicOpenClearing.of_localized_restrictions
