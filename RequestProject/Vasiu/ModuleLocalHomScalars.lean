import RequestProject.Vasiu.ModuleLocalHomAdditive

/-! # Structure-sheaf scalars on canonical local linear maps

A scalar on U acts on a local map by its restriction on each subopen.
This supplies the actual module structures, and the original restriction
maps are semilinear for the structure-sheaf restriction maps.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules}

namespace LocalLinearHom

variable {U : X.Opens}

/-- Local maps are determined by their actual components on all subopens. -/
@[ext]
theorem ext' {f g : LocalLinearHom M N U}
    (h : ∀ (V : Over U) (s : Γ(M, V.left)), f.app V s = g.app V s) : f = g := by
  apply Subtype.ext
  change (show (Over.forget U).op ⋙ M.presheaf ⟶
    (Over.forget U).op ⋙ N.presheaf from f.val) = g.val
  ext V s
  exact h V.unop s

/-- Multiply a local linear map by the restrictions of a scalar on its domain. -/
def scalarMul (r : Γ(X, U)) (f : LocalLinearHom M N U) :
    LocalLinearHom M N U :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
        (HSMul.hSMul (α := Γ(X, V.unop.left))
          (β := Γ(M, V.unop.left) →+ Γ(N, V.unop.left))
          (X.presheaf.map (homOfLE V.unop.hom.le).op r)
          (f.app V.unop).toAddMonoidHom)
     naturality := by
       intro V W i
       ext s
       have hres :
           X.presheaf.map i.unop.left.op
               (X.presheaf.map (homOfLE V.unop.hom.le).op r) =
             X.presheaf.map (homOfLE W.unop.hom.le).op r := by
         have hh : (homOfLE V.unop.hom.le).op ≫ i.unop.left.op =
             (homOfLE W.unop.hom.le).op := Subsingleton.elim _ _
         have hm := X.presheaf.map_comp (homOfLE V.unop.hom.le).op i.unop.left.op
         rw [hh] at hm
         exact (ConcreteCategory.congr_hom hm r).symm
       change HSMul.hSMul (α := Γ(X, W.unop.left)) (β := Γ(N, W.unop.left))
           (X.presheaf.map (homOfLE W.unop.hom.le).op r)
           (f.app W.unop (M.presheaf.map i.unop.left.op s)) =
         N.presheaf.map i.unop.left.op
           (HSMul.hSMul (α := Γ(X, V.unop.left)) (β := Γ(N, V.unop.left))
             (X.presheaf.map (homOfLE V.unop.hom.le).op r) (f.app V.unop s))
       rw [N.map_smul, hres, f.app_naturality i.unop s] }, by
     intro V a s
     change HSMul.hSMul (α := Γ(X, V.left)) (β := Γ(N, V.left))
         (X.presheaf.map (homOfLE V.hom.le).op r) (f.app V (a • s)) =
       a • (HSMul.hSMul (α := Γ(X, V.left)) (β := Γ(N, V.left))
         (X.presheaf.map (homOfLE V.hom.le).op r) (f.app V s))
     rw [(f.app V).map_smul]
     exact smul_comm _ _ _⟩

instance : SMul Γ(X, U) (LocalLinearHom M N U) := ⟨scalarMul⟩

@[simp]
theorem smul_app (r : Γ(X, U)) (f : LocalLinearHom M N U)
    (V : Over U) (s : Γ(M, V.left)) :
    (r • f).app V s =
      HSMul.hSMul (α := Γ(X, V.left)) (β := Γ(N, V.left))
        (X.presheaf.map (homOfLE V.hom.le).op r) (f.app V s) := rfl

instance : Module Γ(X, U) (LocalLinearHom M N U) where
  smul := scalarMul
  one_smul f := by
    apply ext'
    intro V s
    simp only [smul_app, map_one, one_smul]
  mul_smul a b f := by
    apply ext'
    intro V s
    simp only [smul_app, map_mul, mul_smul]
  smul_zero a := by
    apply ext'
    intro V s
    simp only [smul_app, zero_app, smul_zero]
  smul_add a f g := by
    apply ext'
    intro V s
    simp only [smul_app, add_app, smul_add]
  zero_smul f := by
    apply ext'
    intro V s
    simp only [smul_app, map_zero, zero_smul, zero_app]
  add_smul a b f := by
    apply ext'
    intro V s
    simp only [smul_app, map_add, add_smul, add_app]

/-- Restriction of local linear maps respects the actual restricted scalar. -/
theorem restrict_smul (r : Γ(X, U)) (f : LocalLinearHom M N U)
    {V : X.Opens} (hVU : V ≤ U) :
    (r • f).restrict hVU =
      HSMul.hSMul (α := Γ(X, V)) (β := LocalLinearHom M N V)
        (X.presheaf.map (homOfLE hVU).op r) (f.restrict hVU) := by
  apply ext'
  intro W s
  simp only [restrict_app, smul_app]
  have hh : (homOfLE hVU).op ≫ (homOfLE W.hom.le).op =
      (homOfLE ((Over.map (homOfLE hVU)).obj W).hom.le).op :=
    Subsingleton.elim _ _
  have hm := X.presheaf.map_comp (homOfLE hVU).op (homOfLE W.hom.le).op
  rw [hh] at hm
  exact congrArg (fun a : Γ(X, W.left) =>
    HSMul.hSMul (α := Γ(X, W.left)) (β := Γ(N, W.left)) a
      (f.app ((Over.map (homOfLE hVU)).obj W) s))
    (ConcreteCategory.congr_hom hm r)

end LocalLinearHom

/-- The original additive restriction is semilinear for the original ring
restriction, with no chosen cover or trivialization. -/
theorem localLinearHomAbPresheaf_map_smul {U V : X.Opensᵒᵖ} (i : U ⟶ V)
    (r : Γ(X, U.unop)) (f : LocalLinearHom M N U.unop) :
    (localLinearHomAbPresheaf M N).map i (r • f) =
      HSMul.hSMul (α := Γ(X, V.unop)) (β := LocalLinearHom M N V.unop)
        (X.presheaf.map i r) ((localLinearHomAbPresheaf M N).map i f) := by
  simpa only [LocalLinearHom.restrict, homOfLE_leOfHom] using
    (LocalLinearHom.restrict_smul r f i.unop.le)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.LocalLinearHom.scalarMul
#print axioms AlgebraicGeometry.Scheme.Modules.localLinearHomAbPresheaf_map_smul
