module
public import RequestProject.Parshin.PrymPair.Integral
public import RequestProject.Parshin.PrymPair.Intersections
public import RequestProject.Parshin.PrymPair.Lines
public import RequestProject.Parshin.PrymPair.Chart
public import RequestProject.Parshin.PrymPair.Covers
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymPair

/-- The packet's maximal minors are concrete determinants. -/
def packetMinorIdeal {R : Type*} [CommRing R] (M : Matrix (Fin 6) (Fin 189) R) : Ideal R :=
  Ideal.span (Set.range (fun s : Fin 6 → Fin 189 => (M.submatrix id s).det))

theorem packet_fitting_unit {R : Type*} [CommRing R]
    (M : Matrix (Fin 6) (Fin 189) R) (s : Fin 6 → Fin 189) (a : Fin 8 → R)
    (hminor : M.submatrix id s=branchMatrix a)
    (hunits : ∀ i j, i ≠ j → IsUnit (a i-a j)) : packetMinorIdeal M=⊤ := by
  apply Ideal.eq_top_of_isUnit_mem (I := packetMinorIdeal M)
    (Ideal.subset_span (Set.mem_range.mpr ⟨s,rfl⟩))
  rw [hminor]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (ring_invertibility a hunits)

theorem packet_surjective {K V W P : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup P] [Module K P]
    (source : V ≃ₗ[K] (Fin 6 → K)) (target : W ≃ₗ[K] (Fin 6 → K))
    (inclusion : V →ₗ[K] P) (packet : P →ₗ[K] W) (a : Fin 8 → K)
    (h : Function.Injective a)
    (hframe : ∀ v, target (packet (inclusion v))=(branchMatrix a).mulVec (source v)) :
    Function.Surjective packet := by
  have hb := joint_codifferential_bijective source target (packet.comp inclusion) a h hframe
  intro w
  obtain ⟨v,hv⟩ := hb.surjective w
  exact ⟨inclusion v,hv⟩

/-- Adaptive Zariski-open detection from the proved determinant on local
marked affine charts. Standard continuation/base-change supplies the
chart matrices, their frames, and the etale (hence open) chart maps.
The hypothesis identifies matrices, not their rank or determinant. -/
theorem open_contains_hyperelliptic {X I : Type*} [TopologicalSpace X]
    (R : I → Type*) [∀ i, CommRing (R i)]
    (M : ∀ i, Matrix (Fin 6) (Fin 6) (R i))
    (chart : ∀ i, PrimeSpectrum (R i) → X)
    (hopen : ∀ i, IsOpenMap (chart i)) (H : Set X)
    (hrealize : ∀ x ∈ H, ∃ i, ∃ p : PrimeSpectrum (R i),
      ∃ a : Fin 8 → p.asIdeal.ResidueField,
      Function.Injective a ∧ fiberMatrix (M i) p=branchMatrix a ∧ chart i p=x) :
    ∃ U : Set X, IsOpen U ∧ H ⊆ U := by
  let U : Set X := ⋃ i, chart i '' {p | IsUnit (fiberMatrix (M i) p)}
  refine ⟨U,isOpen_iUnion (fun i => hopen i _ (affine_rank_locus_open (M i))),?_⟩
  intro x hx
  obtain ⟨i,p,a,ha,hframe,he⟩ := hrealize x hx
  apply Set.mem_iUnion.mpr
  refine ⟨i,p,?_,he⟩
  change IsUnit (fiberMatrix (M i) p)
  rw [hframe]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (field_nonvanishing a ha).isUnit

/-- The same open is dense once the ordinary irreducibility and existence
inputs for smooth genus-three moduli have been supplied. -/
theorem dense_open_contains_hyperelliptic {X I : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] (R : I → Type*) [∀ i, CommRing (R i)]
    (M : ∀ i, Matrix (Fin 6) (Fin 6) (R i))
    (chart : ∀ i, PrimeSpectrum (R i) → X)
    (hopen : ∀ i, IsOpenMap (chart i)) (H : Set X) (hH : H.Nonempty)
    (hrealize : ∀ x ∈ H, ∃ i, ∃ p : PrimeSpectrum (R i),
      ∃ a : Fin 8 → p.asIdeal.ResidueField,
      Function.Injective a ∧ fiberMatrix (M i) p=branchMatrix a ∧ chart i p=x) :
    ∃ U : Set X, IsOpen U ∧ H ⊆ U ∧ Dense U := by
  obtain ⟨U,hU,hs⟩ := open_contains_hyperelliptic R M chart hopen H hrealize
  exact ⟨U,hU,hs,adaptive_dense hU hH hs⟩
end ArithCoh.Parshin.PrymPair
