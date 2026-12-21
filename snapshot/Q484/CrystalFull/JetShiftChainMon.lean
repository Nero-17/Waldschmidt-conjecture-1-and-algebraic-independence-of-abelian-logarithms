import Q484.CrystalFull.JetShiftMon

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [Fintype σ]

theorem jetShiftMon_derivative (a b : σ → K) (d : σ →₀ ℕ) :
    derivative (jetShiftMon a b d) =
      ∑ i : σ, C (b i * (d i : K)) * jetShiftMon a b (d - Finsupp.single i 1) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [jetShiftMon,derivative_one]
  | single_add i m d _ hne ih =>
    clear hne
    induction m with
    | zero => simpa using ih
    | succ m hm =>
      rw [Finsupp.single_add,add_comm (Finsupp.single i m),add_assoc]
      let e := Finsupp.single i m + d
      let x := Finsupp.single i (1:ℕ)
      have hx : derivative (jetShiftMon a b x) = C (b i) := by
        simp [x,jetShiftMon,Derivation.leibniz,smul_eq_mul,derivative_C,derivative_X]
      change derivative (jetShiftMon a b (x + e)) = _
      rw [jetShiftMon_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,hm,Finset.mul_sum]
      have one : jetShiftMon a b e * C (b i) =
          ∑ j : σ, if i = j then jetShiftMon a b e * C (b i) else 0 := by simp
      rw [one,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change jetShiftMon a b x * (C (b j * (e j : K)) *
        jetShiftMon a b (e - Finsupp.single j 1)) +
        (if i = j then jetShiftMon a b e * C (b i) else 0) =
        C (b j * ((x + e) j : K)) * jetShiftMon a b (x + e - Finsupp.single j 1)
      by_cases hij : i = j
      · subst j
        have he : x + e - x = e := by
          ext t
          simp only [Finsupp.tsub_apply,Finsupp.add_apply]
          omega
        rw [show Finsupp.single i 1 = x from rfl,he,ite_eq_left rfl,
          show (x + e) i = 1 + e i by simp [x],Nat.cast_add,Nat.cast_one,mul_add,mul_one,map_add]
        by_cases hz : e i = 0
        · simp [hz,mul_comm]
        have eq : x + (e - x) = e := by
          ext t
          by_cases hi : i = t
          · subst t
            simp only [Finsupp.add_apply,Finsupp.tsub_apply,x,Finsupp.single_eq_same]
            omega
          · simp [Finsupp.tsub_apply,x,hi]
        rw [mul_left_comm,← jetShiftMon_add,eq]
        ring
      · have eq : x + e - Finsupp.single j 1 = x + (e - Finsupp.single j 1) := by
          ext t
          by_cases hi : i = t
          · subst t
            simp [Finsupp.tsub_apply,Ne.symm hij]
          · simp [Finsupp.tsub_apply,x,hi]
        rw [ite_eq_right hij,add_zero,eq,jetShiftMon_add,
          show (x + e) j = e j by simp [x,hij],mul_left_comm]

end Q484.CrystalFull
