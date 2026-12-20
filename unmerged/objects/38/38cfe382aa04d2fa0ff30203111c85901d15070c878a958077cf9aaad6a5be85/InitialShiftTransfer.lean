import Q484.HeightFull.ShiftTransfer
import Q484.HeightFull.HValueCommonLaw
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K L : Type} [NormedField K] [NormedField L] [CharZero K] [CharZero L]
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
def InitialShiftPair (x y b g₂ : K) (F : PowerSeries K) : Prop :=
  ShiftPair x y (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial)
    (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial) F (C (-2)*ySeries F)

theorem initialShift_map (g : K →+* L) (x y b g₂ : K) :
    PowerSeries.map g (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial) =
      (PowerSeries.mk fun n => initialX (g x) (g y) (g b) (g g₂) n / n.factorial) ∧
    PowerSeries.map g (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial) =
      (PowerSeries.mk fun n => initialY (g x) (g y) (g b) (g g₂) n / n.factorial) := by
  obtain ⟨h,hx,hy,hb⟩ := initial_spec x y b g₂
  obtain ⟨h',hx',hy',hb'⟩ := initial_spec (g x) (g y) (g b) (g g₂)
  have eq := (h.transport g).uniq h' (by simp only [Function.comp_apply,hx,hx'])
    (by simp only [Function.comp_apply,hy,hy']) (by simp only [Function.comp_apply,hb,hb'])
  simp only [Function.comp_apply] at eq
  constructor
  · ext n
    rw [coeff_map,coeff_mk,coeff_mk,map_div₀,map_natCast,(eq n).1]
  · ext n
    rw [coeff_map,coeff_mk,coeff_mk,map_div₀,map_natCast,(eq n).2.1]

theorem initialShift_transfer (f : K →+* ℂ) (g : K →+* L) (x y b g₂ : K) (F : PowerSeries K)
    (h : ShiftPair (f x) (f y)
      (PowerSeries.map f (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial))
      (PowerSeries.map f (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial))
      (PowerSeries.map f F) (PowerSeries.map f (C (-2)*ySeries F))) :
    InitialShiftPair (g x) (g y) (g b) (g g₂) (PowerSeries.map g F) := by
  have e := shift_transfer f g x y (PowerSeries.mk fun n => initialX x y b g₂ n / n.factorial)
    (PowerSeries.mk fun n => initialY x y b g₂ n / n.factorial) F (C (-2)*ySeries F)
  specialize e h
  rw [(initialShift_map g x y b g₂).1,(initialShift_map g x y b g₂).2] at e
  simp only [map_mul,PowerSeries.map_C,map_neg,map_ofNat,series_y_map] at e
  unfold InitialShiftPair
  simpa only [map_neg,map_ofNat] using e
#print axioms initialShift_transfer
end Q484.HeightDisk


