import RequestProject.Parshin.DepthTwoPacket.LocalData
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Model
open ArithCoh.Parshin.SwitchLineThickness

theorem G_span (p : Index) (c : Coeff) : G (span p c)=
    coord c 0 • G (rows p 0)+coord c 1 • G (rows p 1)+coord c 2 • G (rows p 2) := by
  funext i
  fin_cases i <;> simp [G,span] <;> ring

theorem actual_local_transport (p : Index) : (spanSet p).image G=spanSet (perm p) := by
  have hs : (spanSet p).image G ⊆ spanSet (perm p) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hv
    apply (kernel_set _ _).mp
    rw [G_span]
    have h : ∀ r : Fin 3, G (rows p r) ∈ kernel (perm p) := by
      intro r
      exact (kernel_set _ _).mpr ((membership _ _).mpr (generator_images p r))
    exact (kernel (perm p)).add_mem
      ((kernel (perm p)).add_mem ((kernel (perm p)).smul_mem _ (h 0))
        ((kernel (perm p)).smul_mem _ (h 1))) ((kernel (perm p)).smul_mem _ (h 2))
  apply Finset.eq_of_subset_of_card_le hs
  have hi : Function.Injective G := ambientAction.injective
  rw [Finset.card_image_of_injective _ hi,span_card,span_card]

theorem run_agrees (n : ℕ) (p : Index) :
    Orbit.run (fun _ : Fin 1 => localAction) (List.replicate n 0) p=localRun n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,Orbit.run,localRun,localAction] using ih (perm p)

def localCertificate : Orbit.Certificate (fun _ : Fin 1 => localAction) label where
  root := root
  path p := List.replicate (pathLength p) 0
  invariant := by intro i p; exact labels_preserved p
  reaches p := by rw [run_agrees]; exact actual_words p

theorem local_orbit_size (p : Index) :
    (Orbit.orbit (fun _ : Fin 1 => localAction) p).card=if (label p).val<96 then 3 else 6 := by
  rw [Orbit.orbit_eq_cell _ _ localCertificate p]
  exact cell_counts (label p)

theorem local_orbit_size_three_or_six (p : Index) :
    (Orbit.orbit (fun _ : Fin 1 => localAction) p).card=3 ∨
    (Orbit.orbit (fun _ : Fin 1 => localAction) p).card=6 := by
  rw [local_orbit_size]
  split_ifs <;> simp

theorem all_cycle_labels : Finset.univ.image label=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro r
  exact Finset.mem_image.mpr ⟨root r,Finset.mem_univ _,root_label r⟩

theorem three_cycle_labels : (Finset.univ.filter (fun r : Fin 144 => r.val<96)).card=96 := by decide +kernel
theorem six_cycle_labels : (Finset.univ.filter (fun r : Fin 144 => ¬ r.val<96)).card=48 := by decide +kernel

theorem local_cover_not_unramified (p : Index) :
    3 ≤ (Orbit.orbit (fun _ : Fin 1 => localAction) p).card := by
  have h := local_orbit_size_three_or_six p
  omega
end ArithCoh.Parshin.DepthTwoPacket.Model
