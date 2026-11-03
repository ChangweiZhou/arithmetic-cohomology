import RequestProject.Parshin.PicardDirectDeligneSection.TensorCube

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardDirectDeligneSection
variable {R M K N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]
  [AddCommGroup N] [Module R N]

lemma cubeMap_comp (j : M →ₗ[R] K) (k : K →ₗ[R] N) :
    cubeMap (k.comp j)=(cubeMap k).comp (cubeMap j) := by
  simp only [cubeMap,TensorProduct.map_comp]

/-- A genuinely commuting rescaling square transports the direct section.
The geometric square and transport of Sigma still have to be constructed. -/
theorem direct_section_natural {M' K' : Type*}
    [AddCommGroup M'] [Module R M'] [AddCommGroup K'] [Module R K']
    (j : M →ₗ[R] K) (j' : M' →ₗ[R] K') (a : M →ₗ[R] M') (b : K →ₗ[R] K')
    (hsquare : b.comp j=j'.comp a) (sigma : Cube R M) :
    cubeMap b (directSection j sigma)=directSection j' (cubeMap a sigma) := by
  change ((cubeMap b).comp (cubeMap j)) sigma=((cubeMap j').comp (cubeMap a)) sigma
  rw [←cubeMap_comp,←cubeMap_comp,hsquare]

end ArithCoh.Parshin.PicardDirectDeligneSection
