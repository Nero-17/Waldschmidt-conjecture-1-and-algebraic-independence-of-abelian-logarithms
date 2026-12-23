import Q484.Scales.PhysicalLimit

namespace Q484.Unnumbered20
open Q484.Scales Filter

private theorem sharp_loss_nat {m U s k t : ℕ} (hm : 128 ≤ m) (hu : U ≤ m)
    (hs : s ≤ U) (hk : 1 ≤ k) (ht : t ≤ m) :
    let r := (s+2)*(2*k+5*U+6)+5*U+2
    let L := 3*U+1
    let C := k+4*U+6+5*U+L+(2*k+2*L+5)*(s+1)
    C+2*t+k+r*t+1 ≤ k*m^4 := by
  intro r L C
  have hm1 : 1 ≤ m := by omega
  have hm2 : m ≤ k*m := le_mul_of_one_le_left (Nat.zero_le m) hk
  have hk2 : k ≤ k*m := le_mul_of_one_le_right (Nat.zero_le k) hm1
  have h2 : k*m ≤ k*m*m := le_mul_of_one_le_right (Nat.zero_le _) hm1
  have h3 : k*m*m ≤ k*m*m*m := le_mul_of_one_le_right (Nat.zero_le _) hm1
  have hR : (s+2)*(2*k+5*U+6) ≤ 39*(k*m*m) := by
    calc
      _ ≤ (3*m)*(13*(k*m)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hC : (2*k+2*L+5)*(s+1) ≤ 30*(k*m*m) := by
    calc
      _ ≤ (15*(k*m))*(2*m) := Nat.mul_le_mul (by unfold L; omega) (by omega)
      _ = _ := by ring
  have hr : r ≤ 46*(k*m*m) := by unfold r; omega
  have hL : L ≤ 4*(k*m*m) := by unfold L; omega
  have hc : C ≤ 50*(k*m*m) := by unfold C; omega
  have hrt : r*t ≤ 46*(k*m*m*m) := by
    calc
      _ ≤ 46*(k*m*m)*m := Nat.mul_le_mul hr ht
      _ = _ := by ring
  calc
    _ ≤ 128*(k*m*m*m) := by omega
    _ ≤ m*(k*m*m*m) := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

/-- Uniform in the station length, with the polynomial measured in the
original paper level and the fractional budget fixed at two to the U. -/
theorem u29_sharp_loss_growth {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
      let U := auxU k₀ (seq j)
      let k := (seq j)^C₀
      let b : ℕ := 2^U
      let t := U^100
      ∀ s : ℕ, s ≤ U →
        let r := (s+2)*(2*k+5*U+6)+5*U+2
        let L := 3*U+1
        let C := k+4*U+6+5*U+L+(2*k+2*L+5)*(s+1)
        C+2*t+k+r*t+1 ≤ (seq j)^(C₀+4) ∧ (seq j)^(C₀+4) ≤ b := by
  filter_upwards [scale.physical_limit hk₀,
    scale.m_top.eventually (grid_size hk₀ (C₀+4)),
    scale.m_top.eventually (eventually_ge_atTop 128)] with j lim grid hm
  intro U k b t s hs r L C
  have hu : 1 ≤ U := (by decide : 1 ≤ 1024).trans lim.1
  have hu' : U ≤ seq j := (Nat.le_self_pow (by decide : 500 ≠ 0) U).trans lim.2.1
  have ht : t ≤ seq j := (Nat.pow_le_pow_right hu (by decide : 100 ≤ 500)).trans lim.2.1
  have hk : 1 ≤ k := one_le_pow₀ ((by decide : 1 ≤ 128).trans hm)
  refine ⟨?_,grid⟩
  rw [pow_add]
  exact sharp_loss_nat hm hu' hs hk ht

#print axioms u29_sharp_loss_growth
end Q484.Unnumbered20
