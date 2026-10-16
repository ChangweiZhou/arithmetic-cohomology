import RequestProject.Parshin.SwitchLineThickness.OrbitData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partition_16 : ∀ i x, labels 16 (kernelRotation (representatives 16 i) x)=labels 16 x := by decide +kernel
theorem paths_16 : ∀ x, run (representatives 16) (paths 16 x) (roots 16 (labels 16 x))=x := by decide +kernel
theorem counts_16 : ∀ r, (cell 16 r).card=counts 16 r := by decide +kernel
theorem split_counts_16 : ∀ r i, ((cell 16 r).filter (fun x => split (representatives 16 i) x)).card=splitCounts 16 r i := by decide +kernel
theorem quarter_16 : ∀ r i, counts 16 r ≤ 4*splitCounts 16 r i := by decide +kernel
theorem partition_17 : ∀ i x, labels 17 (kernelRotation (representatives 17 i) x)=labels 17 x := by decide +kernel
theorem paths_17 : ∀ x, run (representatives 17) (paths 17 x) (roots 17 (labels 17 x))=x := by decide +kernel
theorem counts_17 : ∀ r, (cell 17 r).card=counts 17 r := by decide +kernel
theorem split_counts_17 : ∀ r i, ((cell 17 r).filter (fun x => split (representatives 17 i) x)).card=splitCounts 17 r i := by decide +kernel
theorem quarter_17 : ∀ r i, counts 17 r ≤ 4*splitCounts 17 r i := by decide +kernel
theorem partition_18 : ∀ i x, labels 18 (kernelRotation (representatives 18 i) x)=labels 18 x := by decide +kernel
theorem paths_18 : ∀ x, run (representatives 18) (paths 18 x) (roots 18 (labels 18 x))=x := by decide +kernel
theorem counts_18 : ∀ r, (cell 18 r).card=counts 18 r := by decide +kernel
theorem split_counts_18 : ∀ r i, ((cell 18 r).filter (fun x => split (representatives 18 i) x)).card=splitCounts 18 r i := by decide +kernel
theorem quarter_18 : ∀ r i, counts 18 r ≤ 4*splitCounts 18 r i := by decide +kernel
theorem partition_19 : ∀ i x, labels 19 (kernelRotation (representatives 19 i) x)=labels 19 x := by decide +kernel
theorem paths_19 : ∀ x, run (representatives 19) (paths 19 x) (roots 19 (labels 19 x))=x := by decide +kernel
theorem counts_19 : ∀ r, (cell 19 r).card=counts 19 r := by decide +kernel
theorem split_counts_19 : ∀ r i, ((cell 19 r).filter (fun x => split (representatives 19 i) x)).card=splitCounts 19 r i := by decide +kernel
theorem quarter_19 : ∀ r i, counts 19 r ≤ 4*splitCounts 19 r i := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
