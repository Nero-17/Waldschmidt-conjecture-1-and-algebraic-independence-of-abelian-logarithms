import Q484.HeightDisk.WeierstrassFrame
import Q484.HeightDisk.JetExists

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1100000

theorem modelSeries_unique (E : WeierstrassCurve K) (W T W' T' : PowerSeries K)
    (hw : LongWEquation E W)
    (ht : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (hw' : LongWEquation E W')
    (ht' : derivative (X*T') = PowerSeries.subst (X*T') (longField E W')) :
    W = W' ∧ T = T' := by
  have h := (longW_existsUnique E).unique hw hw'
  subst W'
  exact ⟨rfl,formalFlow_unique _ _ _ ht ht'⟩

theorem jet_unique {x y b x' y' b' : ℕ → K} {g₂ : K}
    (h : HJet x y b g₂) (h' : HJet x' y' b' g₂)
    (hx : x 0 = x' 0) (hy : y 0 = y' 0) (hb : b 0 = b' 0) :
    x = x' ∧ y = y' ∧ b = b' := by
  have he (n : ℕ) : x n = x' n ∧ y n = y' n ∧ b n = b' n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact ⟨hx,hy,hb⟩
      | succ n =>
        rw [h.dx,h'.dx,h.dy,h'.dy,h.db,h'.db]
        refine ⟨(ih n (by omega)).2.1,?_,(ih n (by omega)).1⟩
        congr 2
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [(ih i hi').1,(ih (n-i) (by omega)).1]
  exact ⟨funext fun n => (he n).1,funext fun n => (he n).2.1,funext fun n => (he n).2.2⟩

#print axioms modelSeries_unique
#print axioms jet_unique
end Q484.HeightDisk
