import Q484.HeightFull.ChosenRationalLocal
import Q484.SignedFull.DirectGridRawBudget
namespace Q484.HeightGrid
open Q484.Signed.Direct
theorem chosen_orbit_precision (p u P M len n t : ℕ) (W H rawPrec A D : ℝ)
    (hw : (u:ℝ)+2 ≤ W) (hm : (M:ℝ) ≤ W) (hp : (P:ℝ) ≤ W)
    (hd : 0 ≤ D) (ha : 0 ≤ A) (h : H ≤ rawPrec) (hr : 0 ≤ rawPrec)
    (hcost : ((t:ℝ)+1)*(A+(20*W+D*((len:ℝ)+1))*((n:ℝ)+2)) ≤ 39*rawPrec) :
    let bits := P+u+(2*u+2*M+(⌈W⌉₊+u+1)+1)+4
    (bits:ℝ) ≤ 10*W ∧
    (if p = 2 then (bits:ℝ) else 0) ≤ 20*W ∧
    (if p = 2 then (bits:ℝ)*2 else 0) ≤ 20*W+D*((len:ℝ)+1) ∧
    gridRawPrecision H (A+(20*W+D*((len:ℝ)+1))*((n:ℝ)+2)) t ≤ rawPrec := by
  intro bits
  have hw₀ : 0 ≤ W := by linarith
  have ceil := Nat.ceil_lt_add_one hw₀
  have hb : (bits:ℝ) ≤ 10*W := by
    unfold bits
    push_cast
    linarith
  have hd' : 0 ≤ D*((len:ℝ)+1) := by positivity
  refine ⟨hb, ?_, ?_, max_le hr ?_⟩
  · split <;> linarith
  · split <;> linarith
  · linarith
#print axioms chosen_orbit_precision
end Q484.HeightGrid
