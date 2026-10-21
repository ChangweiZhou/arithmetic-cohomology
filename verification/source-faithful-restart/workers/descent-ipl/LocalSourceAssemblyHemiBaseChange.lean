import Pi1.Orbicurve.HemiTY

/-! Exact polynomial-coordinate form of the original `multTY_bc` theorem.
The only geometric input is the original field tower and its actual elements
`t,y`; the scalar polynomial map is proved to be its normalization map.
No new ramification/base-change hypothesis is introduced. -/

noncomputable section
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyHemiBaseChange

open AffOrbicurve IntermediateField Polynomial

private theorem contraction_square {A B C D : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (e : A ≃+* B) (f : C ≃+* D) (g : A →+* C) (b : B →+* D)
    (hb : ∀ a, b (e a) = f (g a)) (q : Ideal C) :
    (q.comap f.symm.toRingHom).comap b =
      (q.comap g).comap e.symm.toRingHom := by
  ext z
  change f.symm (b z) ∈ q ↔ g (e.symm z) ∈ q
  have hz : b z = f (g (e.symm z)) := by
    simpa only [RingEquiv.apply_symm_apply] using hb (e.symm z)
  rw [hz, RingEquiv.symm_apply_apply]

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    [IsAlgClosed Ω] [CharZero k] {t : Ω} (y : Ω)
    (htK : Transcendental K t)
    [FiniteDimensional (K₀ k t) (fnTY k t y)]
    [Algebra.IsSeparable (K₀ k t) (fnTY k t y)] [Normal (K₀ k t) (fnTY k t y)]
    [FiniteDimensional (K₀ K t) (fnTY K t y)]
    [Algebra.IsSeparable (K₀ K t) (fnTY K t y)] [Normal (K₀ K t) (fnTY K t y)]

private theorem polynomial_contraction (q : Ideal K[X]) :
    (q.comap (coordRingBotEquiv htK).symm.toRingHom).comap
        (bcMap (bot_mem_bc (k := k) (K := K) (t := t))) =
      (q.comap (Polynomial.mapRingHom (algebraMap k K))).comap
        (coordRingBotEquiv (transcendental_of_bc (K := K) htK)).symm.toRingHom := by
  exact contraction_square
    (coordRingBotEquiv (transcendental_of_bc (K := K) htK)).toRingEquiv
    (coordRingBotEquiv htK).toRingEquiv
    (Polynomial.mapRingHom (algebraMap k K))
    (bcMap (bot_mem_bc (k := k) (K := K) (t := t)))
    (fun a => bcMap_coordRingBotEquiv
      (transcendental_of_bc (K := K) htK) htK a) q

/-- Original stabilizer base change, expressed on the literal polynomial rings.
The generic contraction is retained, with stabilizer one. -/
theorem polynomial_stabilizer_baseChange (q : Ideal K[X]) [q.IsMaximal] :
    (q.comap (Polynomial.mapRingHom (algebraMap k K)) = ⊥ →
      multTY K t y (q.comap (coordRingBotEquiv htK).symm.toRingHom) = 1) ∧
    (q.comap (Polynomial.mapRingHom (algebraMap k K)) ≠ ⊥ →
      multTY K t y (q.comap (coordRingBotEquiv htK).symm.toRingHom) =
        multTY k t y ((q.comap (Polynomial.mapRingHom (algebraMap k K))).comap
          (coordRingBotEquiv (transcendental_of_bc (K := K) htK)).symm.toRingHom)) := by
  let v := q.comap (coordRingBotEquiv htK).symm.toRingHom
  letI : v.IsMaximal := Ideal.comap_isMaximal_of_surjective _
    (coordRingBotEquiv htK).symm.surjective
  have h := multTY_bc (k := k) (K := K) y htK v
  have hc := polynomial_contraction (k := k) (K := K) htK q
  refine ⟨fun hq => h.1 ?_, fun hq => ?_⟩
  · change (q.comap (coordRingBotEquiv htK).symm.toRingHom).comap _ = ⊥
    rw [hc, hq]
    exact Ideal.comap_bot_of_injective _
      (coordRingBotEquiv (transcendental_of_bc (K := K) htK)).symm.injective
  · have hn : v.comap (bcMap (bot_mem_bc (k := k) (K := K) (t := t))) ≠ ⊥ := by
      rw [hc]
      exact fun hz => hq (Ideal.eq_bot_of_comap_eq_bot'
        (coordRingBotEquiv (transcendental_of_bc (K := K) htK)).symm.surjective hz)
    have he := h.2 hn
    change multTY K t y (q.comap (coordRingBotEquiv htK).symm.toRingHom) =
      multTY k t y ((q.comap (coordRingBotEquiv htK).symm.toRingHom).comap
        (bcMap (bot_mem_bc (k := k) (K := K) (t := t)))) at he
    rw [hc] at he
    exact he

end Iut.SourceFaithful.LocalSourceAssemblyHemiBaseChange

#print axioms Iut.SourceFaithful.LocalSourceAssemblyHemiBaseChange.polynomial_stabilizer_baseChange
