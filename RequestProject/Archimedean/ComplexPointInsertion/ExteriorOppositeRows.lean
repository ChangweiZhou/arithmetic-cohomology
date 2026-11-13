module

public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorRowNaturality

/-!
# Exterior comparison of opposite exact rows

Source-only preparation until the bounded isolated check is recorded. The
sections and the splitting square are constructed from the two original arrow
squares. The sole scalar is the checked ordered block-permutation determinant.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean.ComplexPointInsertion

section OppositeRows
variable {U T V U' T' V' : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup T'] [Module ℂ T'] [AddCommGroup V'] [Module ℂ V']
  (E : ExactRow ℂ U T V) (E' : ExactRow ℂ U' T' V')
  (τ : T ≃ₗ[ℂ] T') (a : U ≃ₗ[ℂ] V') (b : U' ≃ₗ[ℂ] V)
  (ha : E'.q.comp (τ.toLinearMap.comp E.i) = a.toLinearMap)
  (hb : E.q.comp (τ.symm.toLinearMap.comp E'.i) = b.toLinearMap)

/-- The other row's injection supplies a section of the original quotient. -/
def oppositeRowSection : E.Section :=
  ⟨τ.symm.toLinearMap.comp (E'.i.comp b.symm.toLinearMap), by
    apply LinearMap.ext
    intro v
    change E.q (τ.symm (E'.i (b.symm v))) = v
    have h := LinearMap.congr_fun hb (b.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h⟩

/-- The first row's injection supplies the reversed quotient section. -/
def oppositeRowSection' : E'.Section :=
  ⟨τ.toLinearMap.comp (E.i.comp a.symm.toLinearMap), by
    apply LinearMap.ext
    intro v
    change E'.q (τ (E.i (a.symm v))) = v
    have h := LinearMap.congr_fun ha (a.symm v)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h⟩

/-- The actual splitting comparison is proved, rather than assumed. -/
theorem oppositeRow_split :
    (E.split (oppositeRowSection E E' τ b hb)).trans τ =
      (LinearEquiv.prodComm ℂ U V).trans
        ((b.symm.prodCongr a).trans
          (E'.split (oppositeRowSection' E E' τ a ha))) := by
  apply LinearEquiv.ext
  rintro ⟨u, v⟩
  change τ (E.i u + τ.symm (E'.i (b.symm v))) =
    E'.i (b.symm v) + τ (E.i (a.symm (a u)))
  rw [map_add, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    add_comm]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ T] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ U'] [FiniteDimensional ℂ T'] [FiniteDimensional ℂ V']

include ha hb

/-- Opposite exact rows exchange the original two exterior blocks, with their
Koszul sign. No equality of the two block ranks is assumed. -/
theorem rowExterior_opposite_tmul (u : TopExterior U) (v : TopExterior V) :
    topExteriorTransport τ (rowExterior E (u ⊗ₜ[ℂ] v)) =
      (-1 : ℂ) ^ (Module.finrank ℂ U * Module.finrank ℂ V) •
        rowExterior E'
          (topExteriorTransport b.symm v ⊗ₜ[ℂ] topExteriorTransport a u) := by
  let x := Module.finBasis ℂ U
  let y := Module.finBasis ℂ V
  let s := oppositeRowSection E E' τ b hb
  let t := oppositeRowSection' E E' τ a ha
  let ε : ℂ := (-1 : ℂ) ^ (Module.finrank ℂ U * Module.finrank ℂ V)
  let bF := orderedSumBasis x y
  let bT := orderedSumBasis y x
  let p := LinearEquiv.prodComm ℂ U V
  let f := (E.split s).trans τ
  let g := (b.symm.prodCongr a).trans (E'.split t)
  let hdim := Nat.add_comm (Module.finrank ℂ U) (Module.finrank ℂ V)
  have hfg : f = p.trans g := oppositeRow_split E E' τ a b ha hb
  have hsign : determinantScalar (bF.reindex (finCongr hdim)) bT p = ε := by
    simpa only [bF, bT, p, ε, orderedSumBasis, finProdBasis] using
      determinantScalar_finProdBasis_prodComm x y
  have hcoord : determinantScalar (bF.reindex (finCongr hdim))
      (bT.map g) f = ε := by
    rw [hfg, determinantScalar_fin_trans bF bT (bT.map g) hdim rfl p g]
    simpa only [finCongr_refl, Module.Basis.reindex_refl,
      determinantScalar_map_basis, one_mul] using hsign
  have htop : topDetVector (bF.map f) = ε • topDetVector (bT.map g) := by
    simpa only [hcoord] using
      topDetVector_map_coordinates bF (bT.map g) hdim f
  have hgen :
      topExteriorTransport τ
          (rowExterior E (topDetVector x ⊗ₜ[ℂ] topDetVector y)) =
        ε • rowExterior E'
          (topExteriorTransport b.symm (topDetVector y) ⊗ₜ[ℂ]
            topExteriorTransport a (topDetVector x)) := by
    rw [rowExterior_topDetVector E x y s,
      topExteriorTransport_topDetVector,
      topExteriorTransport_topDetVector,
      topExteriorTransport_topDetVector,
      rowExterior_topDetVector E' (y.map b.symm) (x.map a) t,
      orderedSumBasis_map_prod_trans]
    have hmap : ((orderedSumBasis x y).map (E.split s)).map τ = bF.map f := by
      apply DFunLike.ext
      intro i
      rfl
    rw [hmap]
    exact htop
  obtain ⟨r, rfl⟩ := topDetVector_spans x u
  obtain ⟨q, rfl⟩ := topDetVector_spans y v
  simp only [TensorProduct.smul_tmul_smul, map_smul]
  rw [hgen]
  simp only [smul_smul]
  congr 1
  dsimp [ε]
  ac_rfl

end OppositeRows
end ArithCoh.Archimedean.ComplexPointInsertion
