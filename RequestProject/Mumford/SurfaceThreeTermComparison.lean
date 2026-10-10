module

public import RequestProject.Mumford.SurfaceProjectiveComparison

/-! Actual three-term comparisons extracted from genuine finite model chain maps. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.Mumford.SurfaceThreeTermComparison
open SurfaceFiniteModel SurfaceFiniteCochain SurfaceProjectiveComparison

variable {R C0 C1 C2 P0 P1 P2 : Type} [CommRing R]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P2] [Module R P2]
  {p0 : P0 →ₗ[R] P1} {p1 : P1 →ₗ[R] P2}
  {d0 : C0 →ₗ[R] C1} {d1 : C1 →ₗ[R] C2}
  (hp : p1 ∘ₗ p0 = 0) (hd : d1 ∘ₗ d0 = 0)

/-- No component map is supplied beyond the original cochain morphism. -/
def cochainMapToThreeTerm
    (u : threeTermCochain p0 p1 hp ⟶ threeTermCochain d0 d1 hd) :
    ThreeTermHom p0 p1 d0 d1 where
  f0 := (u.f 0).hom
  f1 := (u.f 1).hom
  f2 := (u.f 2).hom
  comm01 := by
    have h := congrArg ModuleCat.Hom.hom (u.comm 0 1)
    simpa only [threeTermCochain_d_zero, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using h
  comm12 := by
    have h := congrArg ModuleCat.Hom.hom (u.comm 1 2)
    simpa only [threeTermCochain_d_one, ModuleCat.hom_comp, ModuleCat.hom_ofHom] using h

theorem cochainMapToThreeTerm_map
    (u : threeTermCochain p0 p1 hp ⟶ threeTermCochain d0 d1 hd) :
    threeTermCochainMap hp hd (cochainMapToThreeTerm hp hd u) = u := by
  apply HomologicalComplex.Hom.ext
  funext n
  rcases n with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · exact (isZero_zero (ModuleCat R)).eq_of_src _ _

/-- A genuine quasi-isomorphism gives the actual H0/H1 and final-cokernel bijections. -/
theorem cochainMapToThreeTerm_quasiIso
    (u : threeTermCochain p0 p1 hp ⟶ threeTermCochain d0 d1 hd) [QuasiIso u] :
    IsQuasiIso ((cochainMapToThreeTerm hp hd u).cyclesHom hp hd) ∧
      Function.Bijective (cochainMapToThreeTerm hp hd u).H2map := by
  let f := cochainMapToThreeTerm hp hd u
  letI : QuasiIso (threeTermCochainMap hp hd f) := by
    rw [cochainMapToThreeTerm_map]
    infer_instance
  have h0 : QuasiIsoAt (threeTermCochainMap hp hd f) 0 := inferInstance
  rw [CochainComplex.quasiIsoAt₀_iff, (h0MapData hp hd f).quasiIso_iff] at h0
  have hb0 : Function.Bijective (initialHom f).H0map :=
    (ConcreteCategory.isIso_iff_bijective _).mp h0
  have he0 : (f.cyclesHom hp hd).H0map =
      (cyclesKernelEquiv d0 d1 hd).symm.toLinearMap ∘ₗ (initialHom f).H0map ∘ₗ
        (cyclesKernelEquiv p0 p1 hp).toLinearMap := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  have hc0 : Function.Bijective (f.cyclesHom hp hd).H0map := by
    rw [he0]
    exact (cyclesKernelEquiv d0 d1 hd).symm.bijective.comp
      (hb0.comp (cyclesKernelEquiv p0 p1 hp).bijective)
  have h1 : QuasiIsoAt (threeTermCochainMap hp hd f) 1 := inferInstance
  rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp), (h1MapData hp hd f).quasiIso_iff] at h1
  have hc1 : Function.Bijective (f.cyclesHom hp hd).H1map :=
    (ConcreteCategory.isIso_iff_bijective _).mp h1
  have h2 : QuasiIsoAt (threeTermCochainMap hp hd f) 2 := inferInstance
  rw [quasiIsoAt_iff' _ 1 2 3 (by simp) (by simp), (h2MapData hp hd f).quasiIso_iff] at h2
  exact ⟨⟨hc0, hc1⟩, (ConcreteCategory.isIso_iff_bijective _).mp h2⟩

variable (d0 d1)

/-- Extension to integer degrees contributes no chosen comparison data. -/
def originalModelMap (M N : FiniteThreeTermModel d0 d1 hd)
    (v : modelZ d0 d1 hd M ⟶ modelZ d0 d1 hd N) :
    finiteModelCochain d0 d1 hd M ⟶ finiteModelCochain d0 d1 hd N :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)).preimage v

theorem originalModelMap_quasiIso (M N : FiniteThreeTermModel d0 d1 hd)
    (v : modelZ d0 d1 hd M ⟶ modelZ d0 d1 hd N) [QuasiIso v] :
    QuasiIso (originalModelMap d0 d1 hd M N v) := by
  apply (quasiIso_extendMap_iff _ _ _ ComplexShape.embeddingUpNat).mp
  change QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)).map
    ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)).preimage v))
  rw [Functor.map_preimage]
  infer_instance

/-- Finite models over the original geometric complex have an actual three-term
comparison inducing all three cohomology bijections; none is an input. -/
theorem exists_threeTermModelComparison (M N : FiniteThreeTermModel d0 d1 hd) :
    ∃ f : ThreeTermHom M.differential01 M.differential12 N.differential01 N.differential12,
      IsQuasiIso (f.cyclesHom M.square_zero N.square_zero) ∧ Function.Bijective f.H2map := by
  obtain ⟨v, _, hv⟩ := exists_modelComparison d0 d1 hd M N
  letI := hv
  letI := originalModelMap_quasiIso d0 d1 hd M N v
  exact ⟨cochainMapToThreeTerm M.square_zero N.square_zero (originalModelMap d0 d1 hd M N v),
    cochainMapToThreeTerm_quasiIso M.square_zero N.square_zero _⟩

end ArithCoh.Mumford.SurfaceThreeTermComparison
