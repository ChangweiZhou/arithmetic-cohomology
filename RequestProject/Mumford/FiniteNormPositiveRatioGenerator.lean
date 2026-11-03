module

public import RequestProject.Mumford.FiniteNormOriginalRatio
public import RequestProject.Mumford.FiniteNormGeometricMultiplication
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Unit normalization of the ACTUAL POSITIVE finite norm map

The genuine finite-norm multiplication theorem already proves
an R-linear exterior determinant square
    s : X ⊗ Z ~= Y ⊗ Y
for the actual B-linear product-section multiplication, and
`localNormSquareAlongMultiplication_generator` proves it maps
the transported product-frame top wedge tensored with det B
to the TWO coefficient-frame top wedges with coefficient ONE.

However the original canonical divisor needs the POSITIVE
quotient-line form, not just the exterior square:

  ratioFromNormSquare s :
      X ⊗ Y^dual ~= Y ⊗ Z^dual.

Here we evaluate that *ACTUAL constructed line equivalence*
on genuine normalized generators, using the native
`PairingMaps.quotient_tmul_insert` and the canonical inverse-
line evaluation maps.

If s(x⊗z)=y⊗y, and genuine dual frame functionals fY,fZ
satisfy fY(y)=fZ(z)=1, then

  ratioFromNormSquare s (x⊗fY) = y⊗fZ.

This is equality of ACTUAL integral tensor elements, not
a rank/class argument or a postulated norm comparison.

We instantiate it for the actual finite local algebra B,
invertible B-coefficient module P, and genuine geometric
multiplication m:P⊗_B P ~= T. The local input vectors
are precisely `detVector` of the transported original
section bases, with duals from `detCoordinate`.

Thus the positive norm is unit-normalized on those SAME
local frames, giving the missing map-level normalization
needed before transporting to the fixed original S6
Q1/Q2/B generic coordinates and the already constructed
delta_P,delta_T,delta_B determinant scalars.

This is a LOCAL coefficient-one result; no global S6
Q2/Q1 norm map, Deligne isomorphism or Mumford-13 section
is asserted here.

Uncompiled source candidate. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section ActualPositiveRatioUnitNormalization

variable {R X Y Z : Type*}
  [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [Module.Invertible R Y]
  [AddCommGroup Z] [Module R Z] [Module.Invertible R Z]

/-- Actual normalized element formula for the constructed POSITIVE
quotient-line mate of the genuine multiplication norm square.
Both dual functionals are genuine R-linear maps, not dual
generators chosen after rationalizing. -/
theorem ratioFromNormSquare_generator
    (s : X ⊗[R] Z ≃ₗ[R] Y ⊗[R] Y)
    (x : X) (y : Y) (z : Z)
    (fY : Module.Dual R Y) (fZ : Module.Dual R Z)
    (hs : s (x ⊗ₜ[R] z) = y ⊗ₜ[R] y)
    (hy : fY y = 1) (hz : fZ z = 1) :
    ratioFromNormSquare s (x ⊗ₜ[R] fY) =
      y ⊗ₜ[R] fZ := by
  let i : Z ⊗[R] X ≃ₗ[R] Y ⊗[R] Y :=
    (TensorProduct.comm R Z X).trans s
  let q : Module.Dual R Z ⊗[R] (Y ⊗[R] Y) ≃ₗ[R] X :=
    ArithCoh.DRR.PairingMaps.quotient i
  have hi : i (z ⊗ₜ[R] x) = y ⊗ₜ[R] y := by
    change s (x ⊗ₜ[R] z) = y ⊗ₜ[R] y
    exact hs
  have hq : q (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) = x := by
    calc
      q (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) =
          q (fZ ⊗ₜ[R] i (z ⊗ₜ[R] x)) := by rw [hi]
      _ = fZ z • x :=
        ArithCoh.DRR.PairingMaps.quotient_tmul_insert i z fZ x
      _ = x := by rw [hz, one_smul]
  have hInv :
      (q.rTensor (Module.Dual R Y)).symm (x ⊗ₜ[R] fY) =
        (fZ ⊗ₜ[R] (y ⊗ₜ[R] y)) ⊗ₜ[R] fY := by
    apply (q.rTensor (Module.Dual R Y)).injective
    simp only [LinearEquiv.apply_symm_apply,
      LinearEquiv.rTensor_tmul, hq]
  have hEval :
      ((TensorProduct.comm R Y (Module.Dual R Y)).trans
        (Module.Invertible.linearEquiv R Y))
          (y ⊗ₜ[R] fY) = 1 := by
    change (Module.Invertible.linearEquiv R Y)
      (fY ⊗ₜ[R] y) = 1
    change fY y = 1
    exact hy
  simp only [ratioFromNormSquare, LinearEquiv.trans_apply]
  rw [hInv]
  simp only [TensorProduct.assoc_tmul, LinearEquiv.lTensor_tmul,
    TensorProduct.comm_tmul, hEval, TensorProduct.rid_tmul,
    one_smul]

end ActualPositiveRatioUnitNormalization

section ActualGeometricMultiplication

variable {R B P T : Type*}
  [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup T] [Module B T] [Module R T] [IsScalarTower R B T]
  [Module.Invertible B P]
  {n : ℕ}

/-- The actual local *positive* norm map sends exactly the
original geometric product-frame determinant generator,
paired with the true dual P-frame coordinate functional,
to the coefficient determinant generator paired with
the true dual B-frame coordinate functional.

All frames come from the original finite B-algebra and
the actual multiplication m. Their duals are the native
`detCoordinate` maps evaluated on `detVector`, so the
coefficient of this positive Q2/Q1 map is precisely ONE. -/
theorem localOriginalPositiveNormRatio_generator
    (b : Module.Basis (Fin n) R B)
    (m : P ⊗[B] P ≃ₗ[B] T) :
    letI : Module.Free B P :=
      invertible_free_of_finite_local (R := R) (B := B) P
    let e := freeInvertibleFrame (B := B) (P := P)
    let bP := frameBasis b e
    let bT := (frameBasis b (tensorFrame e e)).map
      (m.restrictScalars R)
    localOriginalPositiveNormRatio b m
      (detVector bT ⊗ₜ[R]
        (detCoordinate bP).toLinearMap) =
      detVector bP ⊗ₜ[R] (detCoordinate b).toLinearMap := by
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e := freeInvertibleFrame (B := B) (P := P)
  let bP := frameBasis b e
  let bT := (frameBasis b (tensorFrame e e)).map
    (m.restrictScalars R)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate bP).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate b).symm
  have hSquare :
      localNormSquareAlongMultiplication b m
        (detVector bT ⊗ₜ[R] detVector b) =
          detVector bP ⊗ₜ[R] detVector bP :=
    localNormSquareAlongMultiplication_generator b m e e
  change ratioFromNormSquare
      (localNormSquareAlongMultiplication b m)
        (detVector bT ⊗ₜ[R] (detCoordinate bP).toLinearMap) =
      detVector bP ⊗ₜ[R] (detCoordinate b).toLinearMap
  exact ratioFromNormSquare_generator
    (localNormSquareAlongMultiplication b m)
    (detVector bT) (detVector bP) (detVector b)
    (detCoordinate bP).toLinearMap
    (detCoordinate b).toLinearMap hSquare
    (detCoordinate_detVector bP)
    (detCoordinate_detVector b)

end ActualGeometricMultiplication

end ArithCoh.Mumford.FiniteNormSquare
