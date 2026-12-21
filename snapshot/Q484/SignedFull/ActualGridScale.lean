import Q484.TraceNext.PaperWidth
import Q484.TraceNext.DimensionPaper

namespace Q484.TraceNext
open Q484.Compression Q484.Scales Q484.Upper Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem actualGridScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F := collapsedFull P (Fin k → β)
    let R := ⌈2*smoothR m⌉₊
    let J := ⌈(m:ℝ)*smoothR m^20⌉₊
    0 < jetOrder m ∧ 2 ≤ R ∧ 0 < J ∧ 0 < (Fᶜ).card ∧
    R^18*((Fᶜ).card*(Fintype.card β ^ Fintype.card (Fin k)*m)) ≤ J ∧
    4*R^3*Fintype.card (Fin k × β)*d*(J+F.card*(m-1)) ≤ jetOrder m ∧
    J ≤ jetOrder m := by
  filter_upwards [paperWidth scale hk hd,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i width hr
  intro m β P F R J
  obtain ⟨hR,hJ,hproper,hbudget,hsize,_⟩ := width
  have hjet : J ≤ jetOrder m := (paper_jet_orders m k hr).1
  exact ⟨hJ.trans_le hjet,hR,hJ,hproper,hbudget,hsize,hjet⟩

end Q484.TraceNext
