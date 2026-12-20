import Q484.CompareFull.PrincipalTransport
import Q484.CompareFull.InstallBudget
namespace Q484.CompareFull
open Q484.Compression Q484.Upper Q484.Scales Q484.TraceNext Q484.Smooth Q484.Stopping Filter
open scoped Classical
set_option maxHeartbeats 2000000
private theorem manyStreamBigBound (m n d f r : ℕ) (hr : 8 ≤ r) (hd : d ≤ r)
    (hf : f ≤ r) (hn : n ≤ r^2) (h : jetOrder m ≤ m*r^40) (k : ℕ) :
    4*r^19*n*d*(jetOrder m+f*(m-1)) ≤ m*r^(k+65) := by
  have hr' : 1 ≤ r := by omega
  have h' : f*(m-1) ≤ m*r^40 := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (hf.trans (le_self_pow₀ hr' (by decide : (40:ℕ) ≠ 0)))
  calc
    _ ≤ 4*r^19*(r^2)*r*(m*r^40+m*r^40) := by gcongr
    _ = m*(8*r^62) := by ring
    _ ≤ m*(r*r^62) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = m*r^63 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_pow_right₀ hr' (by omega))

theorem manyStreamBig {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let F := collapsedFull P (Fin k → β)
    4*⌈smoothR m⌉₊^19*Fintype.card (Fin k × β)*d*(jetOrder m+F.card*(m-1)) ≤ m*⌈smoothR m⌉₊^(k+65) := by
  filter_upwards [paperWidthCards scale k d, principalInstallBudget scale hk hd 0,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (d:ℝ))] with i hf bud hd'
  intro m β P F
  have cast (t : ℕ) (h : (t:ℝ) ≤ smoothR m) : t ≤ ⌈smoothR m⌉₊ :=
    Nat.cast_le (α:=ℝ) |>.mp (h.trans (Nat.le_ceil _))
  apply manyStreamBigBound m _ d F.card _ (cast 8 (by simpa using bud.1))
    (cast d hd') (cast F.card hf.1) bud.2.2.1
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smoothR_pos m).le (Nat.le_ceil _) _) (Nat.cast_nonneg _)
#print axioms manyStreamBig
end Q484.CompareFull

