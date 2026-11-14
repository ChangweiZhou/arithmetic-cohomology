module
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The SAME inverse-resolvent graph construction already used for the radial
spin operator, proved once for a genuine bounded injective self-adjoint
resolvent. The unbounded domain and self-adjointness are conclusions. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.HilbertResolvent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (R : E →L[ℂ] E)

def graphParametrization : E →ₗ[ℂ] E × E :=
  R.toLinearMap.prod (LinearMap.id - R.toLinearMap)
def graphRelation : Submodule ℂ (E × E) := LinearMap.range (graphParametrization R)
def laplacian : E →ₗ.[ℂ] E := (graphRelation R).toLinearPMap

variable (hR : Function.Injective R) (hself : IsSelfAdjoint R)

include hR hself in
theorem denseRange : DenseRange R := by
  have hk : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr hR
  have hc := R.orthogonal_ker
  rw [hk,Submodule.bot_orthogonal_eq_top,hself.adjoint_eq] at hc
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hc.symm

include hR in
theorem relation_zero (p : E × E) (hp : p ∈ graphRelation R) (h0 : p.1 = 0) : p.2 = 0 := by
  rcases hp with ⟨f,rfl⟩
  change R f = 0 at h0
  have hf : f = 0 := hR (by simpa using h0)
  subst f
  simp [graphParametrization]

include hR in
theorem graph_eq : (laplacian R).graph = graphRelation R :=
  Submodule.toLinearPMap_graph_eq _ (relation_zero R hR)

include hR in
theorem forcing (u : (laplacian R).domain) :
    ∃ f : E, R f = (u : E) ∧ laplacian R u = f - R f := by
  have hu := (laplacian R).mem_graph u
  rw [graph_eq R hR] at hu
  rcases hu with ⟨f,hf⟩
  exact ⟨f,congrArg Prod.fst hf,(congrArg Prod.snd hf).symm⟩

include hR in
theorem resolvent_mem_graph (f : E) : (R f,f - R f) ∈ (laplacian R).graph := by
  rw [graph_eq R hR]
  exact ⟨f,rfl⟩

include hR in
theorem resolvent_mem_domain (f : E) : R f ∈ (laplacian R).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := laplacian R) (resolvent_mem_graph R hR f)

include hR in
theorem on_resolvent (f : E) :
    laplacian R ⟨R f,resolvent_mem_domain R hR f⟩ = f - R f := by
  apply (laplacian R).mem_graph_snd_inj
    ((laplacian R).mem_graph ⟨R f,resolvent_mem_domain R hR f⟩) (resolvent_mem_graph R hR f)
  rfl

include hR in
theorem mem_domain_iff (x : E) : x ∈ (laplacian R).domain ↔ ∃ f, R f = x := by
  constructor
  · intro hx
    obtain ⟨f,hf,_⟩ := forcing R hR ⟨x,hx⟩
    exact ⟨f,hf⟩
  · rintro ⟨f,rfl⟩
    exact resolvent_mem_domain R hR f

include hR hself in
theorem denseDomain : Dense ((laplacian R).domain : Set E) := by
  apply (denseRange R hR hself).mono
  rintro _ ⟨f,rfl⟩
  exact resolvent_mem_domain R hR f

include hR hself in
theorem formalAdjoint : (laplacian R).IsFormalAdjoint (laplacian R) := by
  intro u v
  obtain ⟨f,hf,hLf⟩ := forcing R hR u
  obtain ⟨g,hg,hLg⟩ := forcing R hR v
  rw [hLf,hLg,← hf,← hg,inner_sub_left,inner_sub_right]
  exact congrArg (fun z : ℂ => z - ⟪R f,R g⟫_ℂ) (hself.isSymmetric f g).symm

include hR hself in
theorem adjoint_resolvent (y : (laplacian R).adjoint.domain) :
    R ((y : E) + (laplacian R).adjoint y) = (y : E) := by
  apply ext_inner_right ℂ
  intro v
  have ha := LinearPMap.adjoint_isFormalAdjoint (denseDomain R hR hself)
    y ⟨R v,resolvent_mem_domain R hR v⟩
  rw [on_resolvent R hR] at ha
  calc
    ⟪R ((y : E) + (laplacian R).adjoint y),v⟫_ℂ =
        ⟪(y : E) + (laplacian R).adjoint y,R v⟫_ℂ := hself.isSymmetric _ _
    _ = ⟪(y : E),R v⟫_ℂ + ⟪(laplacian R).adjoint y,R v⟫_ℂ := inner_add_left _ _ _
    _ = ⟪(y : E),R v⟫_ℂ + ⟪(y : E),v - R v⟫_ℂ := by rw [ha]
    _ = ⟪(y : E),v⟫_ℂ := by rw [inner_sub_right]; abel

include hR hself in
theorem adjoint_mem_domain (y : (laplacian R).adjoint.domain) : (y : E) ∈ (laplacian R).domain := by
  rw [mem_domain_iff R hR]
  exact ⟨(y : E) + (laplacian R).adjoint y,adjoint_resolvent R hR hself y⟩

include hR hself in
theorem adjoint_eq (y : (laplacian R).adjoint.domain) :
    laplacian R ⟨(y : E),adjoint_mem_domain R hR hself y⟩ = (laplacian R).adjoint y := by
  let f : E := (y : E) + (laplacian R).adjoint y
  have hf : R f = (y : E) := adjoint_resolvent R hR hself y
  calc
    _ = laplacian R ⟨R f,resolvent_mem_domain R hR f⟩ :=
      congrArg (laplacian R) (Subtype.ext hf.symm)
    _ = f - R f := on_resolvent R hR f
    _ = _ := by rw [hf]; dsimp [f]; abel

include hR hself in
theorem isSelfAdjoint : IsSelfAdjoint (laplacian R) := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · refine ⟨?_,?_⟩
    · intro x hx
      exact adjoint_mem_domain R hR hself ⟨x,hx⟩
    · intro x y hxy
      have hy : y = ⟨(x : E),adjoint_mem_domain R hR hself x⟩ := Subtype.ext hxy.symm
      rw [hy]
      exact (adjoint_eq R hR hself x).symm
  · exact (formalAdjoint R hR hself).le_adjoint (denseDomain R hR hself)

end ArithCoh.Jorgenson.Degeneration.HilbertResolvent
