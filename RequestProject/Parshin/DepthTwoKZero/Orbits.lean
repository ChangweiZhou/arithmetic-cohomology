import RequestProject.Parshin.DepthTwoKZero.Transport
import RequestProject.Parshin.DepthTwoKZero.Counts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoKZero
open DepthTwoPacket.Model SwitchLineThickness

theorem coefficient_3 : (3:ZMod 4)=-1 := by decide +kernel
theorem coefficient_4 : (4:ZMod 4)=0 := by decide +kernel
theorem coefficient_8 : (8:ZMod 4)=0 := by decide +kernel
theorem coefficient_9 : (9:ZMod 4)=1 := by decide +kernel
theorem coefficient_12 : (12:ZMod 4)=0 := by decide +kernel

theorem transform_span (g : Gen) (p : Index) (c : Coeff) :
 transform g (span p c)=coord c 0 • transform g (rows p 0)+
 coord c 1 • transform g (rows p 1)+coord c 2 • transform g (rows p 2) := by
 funext k
 simp only [transform,span,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 simp_rw [mul_add,Finset.sum_add_distrib]
 congr 1
 · congr 1 <;> (rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring)
 · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

def backward (g : Gen) (v : V) : V := (2:ZMod 4) • v-transform g v

theorem transform_left (g : Gen) (v : V) : backward g (transform g v)=v := by
 fin_cases g <;> funext k <;> fin_cases k <;>
 simp [backward,transform,actionMatrix,Fin.sum_univ_succ] <;> ring_nf <;>
 simp [coefficient_3,coefficient_4,coefficient_8,coefficient_9,coefficient_12] <;> ring

theorem transform_injective (g : Gen) : Function.Injective (transform g) :=
 Function.LeftInverse.injective (transform_left g)

theorem transform_symplectic (g : Gen) (x y : V) : pair (transform g x) (transform g y)=pair x y := by
 fin_cases g <;> simp [transform,actionMatrix,Fin.sum_univ_succ,pair] <;> ring_nf <;>
 simp [coefficient_3,coefficient_4,coefficient_8,coefficient_9,coefficient_12] <;> ring

theorem transform_fixed_U (g : Gen) (a : Fin 16) : transform g (u a)=u a := by
 fin_cases g <;> funext k <;> fin_cases k <;>
 simp [transform,actionMatrix,Fin.sum_univ_succ,u] <;> ring_nf <;>
 simp [coefficient_3,coefficient_4,coefficient_8,coefficient_9,coefficient_12] <;> ring

theorem actual_transport (g : Gen) (p : Index) : (spanSet p).image (transform g)=spanSet (perm g p) := by
 have hs : (spanSet p).image (transform g) ⊆ spanSet (perm g p) := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
  apply (kernel_set _ _).mp
  rw [transform_span]
  have h : ∀ r : Fin 3, transform g (rows p r)∈kernel (perm g p) := by
   intro r
   exact (kernel_set _ _).mpr ((membership _ _).mpr (generator_images g p r))
  exact (kernel (perm g p)).add_mem
   ((kernel (perm g p)).add_mem ((kernel (perm g p)).smul_mem _ (h 0))
    ((kernel (perm g p)).smul_mem _ (h 1))) ((kernel (perm g p)).smul_mem _ (h 2))
 apply Finset.eq_of_subset_of_card_le hs
 rw [Finset.card_image_of_injective _ (transform_injective g),span_card,span_card]

def orbitCertificate : Orbit.Certificate action label where
 root := root
 path := path
 invariant := label_preserved
 reaches := words_reach

theorem actual_orbit_size (p : Index) : (Orbit.orbit action p).card=192 := by
 rw [Orbit.orbit_eq_cell _ _ orbitCertificate p]
 exact cell_sizes (label p)

theorem orbit_colors (p : Index) :
 ((Orbit.orbit action p).filter (fun q => factorCount q=0)).card=(if label p=0 then 144 else 160) ∧
 ((Orbit.orbit action p).filter (fun q => factorCount q=1)).card=(if label p=0 then 8 else 32) ∧
 ((Orbit.orbit action p).filter (fun q => factorCount q=3)).card=(if label p=0 then 40 else 0) := by
 rw [Orbit.orbit_eq_cell _ _ orbitCertificate p]
 simpa only [Orbit.cell,Finset.filter_filter,factors_verified] using cell_colors (label p)

theorem orbit_contains_bad (p : Index) :
 ∃ q, Orbit.Connected action p q ∧ 0<factorCount q := by
 refine ⟨badWitness (label p),?_,?_⟩
 · apply (Orbit.connected_iff_label action label orbitCertificate p _).mpr
   exact (bad_witness (label p)).1.symm
 · rw [factors_verified]; exact (bad_witness (label p)).2

theorem run_closed (S : Set Index) (h : ∀ g p, p∈S → action g p∈S)
 (w : List Gen) (p : Index) (hp : p∈S) : Orbit.run action w p∈S := by
 induction w generalizing p with
 | nil => exact hp
 | cons g w ih => exact ih (action g p) (h g p hp)

/-- The ten compatible transformations suffice. They are not asserted to be
geometric monodromy or arithmetic Galois generators. -/
theorem no_nonempty_good_invariant_subset (S : Set Index)
 (h : ∀ g p, p∈S → action g p∈S)
 (good : ∀ p∈S, factorCount p=0) : S=∅ := by
 apply Set.eq_empty_iff_forall_notMem.mpr
 intro p hp
 have hb := run_closed S h (escape p) p hp
 rw [escape_reaches] at hb
 have hpos := (bad_witness (label p)).2
 rw [← factors_verified,good _ hb] at hpos
 omega
end ArithCoh.Parshin.DepthTwoKZero
