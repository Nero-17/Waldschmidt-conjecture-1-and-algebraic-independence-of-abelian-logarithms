import Q484.HeightFull.ChosenShiftRec
namespace Q484.Signed.Direct
open MvPowerSeries
variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 800000
noncomputable section

def chosenShiftTerm (f : ℕ → MvPowerSeries (Fin d) K) (T : MvPowerSeries (Fin d) K)
    (n h : ℕ) := C ((h.factorial : K)⁻¹) * f (n+h) * T^h

theorem chosenShiftTaylor (f g : ℕ → MvPowerSeries (Fin d) K)
    (T : MvPowerSeries (Fin d) K) (u v : Fin d → K)
    (h0 : ∀ n, HasSum (fun h : ℕ => constantCoeff (f (n+h)) / (h.factorial : K) *
      constantCoeff T ^ h) (constantCoeff (g n)))
    (hf : ∀ n j, pderiv j (f n) = C (u j) * f (n+1))
    (hg : ∀ n j, pderiv j (g n) = C (u j + v j) * g (n+1))
    (ht : ∀ j, pderiv j T = C (v j)) :
    ∀ (m : Fin d →₀ ℕ) n, HasSum (fun h => coeff m (chosenShiftTerm f T n h)) (coeff m (g n)) := by
  refine chosenShiftRec (chosenShiftTerm f T) g u v ?_ ?_ hg
  · intro n
    convert h0 n using 1
    funext h
    simp only [chosenShiftTerm,map_mul,map_pow,constantCoeff_C,div_eq_mul_inv]
    ring
  intro n h j
  cases h with
  | zero => simp [chosenShiftTerm,hf]
  | succ h =>
    have he : C ((((h+1).factorial : K))⁻¹) * (↑(h+1) : MvPowerSeries (Fin d) K) =
        C ((h.factorial : K)⁻¹) := by
      rw [← map_natCast (C (σ:=Fin d) (R:=K)),← map_mul,Nat.factorial_succ,Nat.cast_mul]
      have hn : ((h+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
      rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ hn,mul_one]
    simp only [chosenShiftTerm,Derivation.leibniz,pderiv_C,Derivation.leibniz_pow,
      hf,ht,smul_eq_mul, Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      show n+1+h = n+(h+1) by omega]
    rw [← he]
    simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
#print axioms chosenShiftTaylor
end
end Q484.Signed.Direct

