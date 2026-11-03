import RequestProject.Parshin.CompactPlucker.SelectedMinors
import RequestProject.Parshin.Envelope.Archimedean
import Mathlib.Topology.Instances.Matrix

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CompactPlucker
open Filter Set
open scoped Topology

def fsHeight (b z : ℂ) : ℝ := 1+‖b‖^2+‖z‖^2
lemma fsHeight_pos (b z : ℂ) : 0<fsHeight b z := by
  unfold fsHeight
  nlinarith [sq_nonneg ‖b‖,sq_nonneg ‖z‖]

def quadraticFSMinor (r z0 z1 z2 w0 w1 v : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal (fun i => ((fsHeight (![0,0,0,1,1,r] i)
    (![z0,z1,z2,w0,w1,v] i) : ℂ))⁻¹)*quadraticMinor r z0 z1 z2 w0 w1 v

theorem quadratic_fs_nonzero (r z0 z1 z2 w0 w1 v : ℂ) (hr : r^2-r+1=0)
    (hz01 : z0 ≠ z1) (hz02 : z0 ≠ z2) (hz12 : z1 ≠ z2) (hw : w0 ≠ w1) :
    (quadraticFSMinor r z0 z1 z2 w0 w1 v).det ≠ 0 := by
  apply normalized_minor_nonzero
  · intro i
    exact_mod_cast (fsHeight_pos _ _).ne'
  · exact quadratic_minor_nonzero _ _ _ _ _ _ _ hr hz01 hz02 hz12 hw

/-- Subsets counted exactly once, in contrast with the r!-weighted sum over all selections. -/
def packetMass {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℂ) : ℝ :=
  Envelope.minorMass A.transpose
def packetNorm {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℂ) : ℝ :=
  Real.sqrt (packetMass A)

lemma continuous_packet_mass {r m : ℕ} :
    Continuous (packetMass : Matrix (Fin m) (Fin r) ℂ→ℝ) := by
  unfold packetMass Envelope.minorMass
  apply continuous_finset_sum
  intro s _
  have hc : Continuous (fun A : Matrix (Fin m) (Fin r) ℂ =>
      (A.transpose.submatrix id (Envelope.selection s)).det) := by fun_prop
  exact hc.norm.pow 2
lemma continuous_packet_norm {r m : ℕ} :
    Continuous (packetNorm : Matrix (Fin m) (Fin r) ℂ→ℝ) :=
  Real.continuous_sqrt.comp continuous_packet_mass

lemma packet_mass_nonneg {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℂ) : 0≤packetMass A := by
  unfold packetMass Envelope.minorMass
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma selected_minor_le_norm {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℂ)
    (j : Fin r ↪o Fin m) : ‖(A.submatrix j id).det‖≤packetNorm A := by
  let s : Set.powersetCard (Fin m) r := Set.powersetCard.ofFinEmbEquiv j
  have hs : A.transpose.submatrix id (Envelope.selection s)=(A.submatrix j id).transpose := by
    ext i k
    simp [s,Envelope.selection,Matrix.submatrix_apply,Matrix.transpose_apply]
  apply Real.le_sqrt_of_sq_le
  have h := Envelope.selected_minor_le_mass A.transpose s
  rw [hs,Matrix.det_transpose] at h
  exact h

lemma packet_norm_positive {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℂ)
    (j : Fin r ↪o Fin m) (hj : (A.submatrix j id).det ≠ 0) : 0<packetNorm A :=
  lt_of_lt_of_le (norm_pos_iff.mpr hj) (selected_minor_le_norm A j)

/-- A single minor limit already proves a one-sided full-packet lower bound.
There is no upper or full-matrix limit premise in this producer. -/
theorem noncollapse_from_minor_limit {r m : ℕ} (A : ℕ→Matrix (Fin m) (Fin r) ℂ)
    (j : Fin r ↪o Fin m) (d : ℂ) (hd : d ≠ 0)
    (hlim : Tendsto (fun n => ((A n).submatrix j id).det) atTop (𝓝 d)) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤packetNorm (A n) := by
  have hp : 0<‖d‖ := norm_pos_iff.mpr hd
  refine ⟨‖d‖/2,by positivity,?_⟩
  have he := hlim.norm.eventually (Ioi_mem_nhds (by linarith : ‖d‖/2<‖d‖))
  filter_upwards [he] with n hn
  exact hn.le.trans (selected_minor_le_norm (A n) j)

/-- Root labelling and normalized-row convergence are uninstantiated inputs;
positive finite limits and two-sided eventual bounds are produced from them. -/
theorem packet_limit_bounds {r m : ℕ} (A : ℕ→Matrix (Fin m) (Fin r) ℂ)
    (A0 : Matrix (Fin m) (Fin r) ℂ) (hA : Tendsto A atTop (𝓝 A0))
    (j : Fin r ↪o Fin m) (hj : (A0.submatrix j id).det ≠ 0) :
    Tendsto (fun n => packetNorm (A n)) atTop (𝓝 (packetNorm A0)) ∧
      ∃ c C : ℝ, 0<c ∧ ∀ᶠ n in atTop, c≤packetNorm (A n) ∧ packetNorm (A n)≤C := by
  have hp := packet_norm_positive A0 j hj
  have hl := continuous_packet_norm.continuousAt.tendsto.comp hA
  refine ⟨hl,packetNorm A0/2,2*packetNorm A0,by positivity,?_⟩
  have he := hl.eventually (Ioo_mem_nhds (by linarith : packetNorm A0/2<packetNorm A0)
    (by linarith : packetNorm A0<2*packetNorm A0))
  exact he.mono fun _ h => ⟨h.1.le,h.2.le⟩

theorem correlated_ratio_limit {m r1 r2 : ℕ}
    (A : ℕ→Matrix (Fin m) (Fin r1) ℂ) (B : ℕ→Matrix (Fin m) (Fin r2) ℂ)
    (A0 : Matrix (Fin m) (Fin r1) ℂ) (B0 : Matrix (Fin m) (Fin r2) ℂ)
    (hA : Tendsto A atTop (𝓝 A0)) (hB : Tendsto B atTop (𝓝 B0))
    (j1 : Fin r1 ↪o Fin m) (j2 : Fin r2 ↪o Fin m)
    (h1 : (A0.submatrix j1 id).det ≠ 0) (h2 : (B0.submatrix j2 id).det ≠ 0) :
    Tendsto (fun n => Real.log (packetNorm (B n))-4*Real.log (packetNorm (A n)))
      atTop (𝓝 (Real.log (packetNorm B0)-4*Real.log (packetNorm A0))) := by
  have ha := (packet_limit_bounds A A0 hA j1 h1).1.log
    (packet_norm_positive A0 j1 h1).ne'
  have hb := (packet_limit_bounds B B0 hB j2 h2).1.log
    (packet_norm_positive B0 j2 h2).ne'
  exact hb.sub (tendsto_const_nhds.mul ha)
end ArithCoh.Parshin.CompactPlucker
