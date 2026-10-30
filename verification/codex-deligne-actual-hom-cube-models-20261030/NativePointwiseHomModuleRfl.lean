import RequestProject.Deligne.ArithmeticNegativeCubeModelHead
noncomputable section
private def nativeHomModule {R A B : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    Module R (A →ₗ[R] B) := inferInstance
example {R A B : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] :
    nativeHomModule (R := R) (A := A) (B := B) = (inferInstance : Module R (A →ₗ[R] B)) := rfl
