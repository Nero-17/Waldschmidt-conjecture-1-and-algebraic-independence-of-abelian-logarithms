import Q484.Compression.ChainOutput

namespace Q484.Compression
open Q484.Smooth

variable {I E S W L : Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W]

theorem chain_output_of_original_margin (U V : L → Matrix I I ℂ) (terms : S → List (ℂ × List L))
    (corr : S → Matrix I I ℂ) (word : W → List S)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ)
    (B R P C x y z loss : ℝ)
    (hB : 1 ≤ B) (hd : 0 ≤ x+y+z) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (h : ∀ l i j, entryApprox B (x+y+z) (U l i j) (V l i j))
    (hu : ∀ s i j, ‖(station U (terms s) + corr s) i j‖ + P * (x+y+z) ≤ R)
    (ho : ∀ i j, ‖out i j‖ ≤ R) (hi : ∀ i j, ‖input i j‖ ≤ R)
    (hs : ∀ s, stationCost (Fintype.card I) B (terms s) ≤ P)
    (hw : ∀ w, (Fintype.card I : ℝ) * R *
      ((Fintype.card I : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (W × E × E) : ℝ) * C ≤ (2 : ℝ) ^ loss) :
    Real.sqrt (∑ a, ‖slice (fun s => station U (terms s) + corr s) word out input a -
      slice (fun s => station V (terms s) + corr s) word out input a‖ ^ 2) ≤
        (x+y+z) * (2 : ℝ) ^ loss := by
  refine chain_output U V terms corr word out input B R P C x y z loss hB hd hp hc h ?_ ?_ ho hi hs hw hcost
  · intro s i j
    exact (le_add_of_nonneg_right (mul_nonneg hp hd)).trans (hu s i j)
  · intro s i j
    have e := rounded_station_error U V B (x+y+z) hB hd h (terms s) (corr s) i j
    rw [stationCost_mul] at e
    have d := e.trans (mul_le_mul_of_nonneg_right (hs s) hd)
    rw [norm_sub_rev] at d
    have b := norm_sub_norm_le ((station V (terms s) + corr s) i j)
      ((station U (terms s) + corr s) i j)
    exact (sub_le_iff_le_add'.mp (b.trans d)).trans (hu s i j)

end Q484.Compression
