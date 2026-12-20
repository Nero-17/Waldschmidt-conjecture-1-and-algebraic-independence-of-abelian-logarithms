import Q484.SingleCrystal.StreamDirectionSmallArch
namespace Q484.CompareFull
open Q484.JointCrystal Q484.CrystalFull Q484.Crystal Q484.HeightGrid Q484.Height Filter
variable {S I J : Type} [Fintype S] [DecidableEq S] {d : ℕ}
    (h : Fin d ≃ Letter S) (A : Frame ℂ)

theorem streamDirectionPower (ha : A.det ≠ 0) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {D L : ℕ} (lift : S × Fin 5 ↪ MarkParam I J)
      (hL : L ≤ D+1) (x : MarkParam I J → Fin L), L ≤ m^b →
      let y := streamDirectionSmallNode lift hL x
      let M := manyBoxBasis h A (fun u => A * manyNodeMatrix ℂ y u)
      ∃ Z : Matrix (Fin d) (Fin d) ℂ, Z * M = 1 ∧
        (∀ i j, ‖M i j‖ ≤ (m:ℝ)^(5*b+1)) ∧ (∀ i j, ‖Z i j‖ ≤ (m:ℝ)^(5*b+1)) := by
  obtain ⟨C,hC,all⟩ := streamDirectionSmallArch (I:=I) (J:=J) h A ha
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C*2^5)),ht.eventually (eventually_ge_atTop 1)]
    with m hm hm₁
  intro D L lift hL x hl y M
  obtain ⟨Z,hZ,hf,hi⟩ := all lift hL x
  have hu : 1+(L:ℝ) ≤ 2*(m:ℝ)^b := by
    rw [two_mul]
    exact add_le_add (one_le_pow₀ hm₁) (by exact_mod_cast hl)
  have hb : C * (1+(L:ℝ))^5 ≤ (m:ℝ)^(5*b+1) := by
    calc
      _ ≤ C * (2*(m:ℝ)^b)^5 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hu _) hC.le
      _ = C*2^5 * (m:ℝ)^(5*b) := by rw [mul_pow,← pow_mul,Nat.mul_comm b 5,mul_assoc]
      _ ≤ (m:ℝ) * (m:ℝ)^(5*b) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by rw [pow_succ,mul_comm]
  exact ⟨Z,hZ,fun i j => (hf i j).trans hb,fun i j => (hi i j).trans hb⟩

#print axioms streamDirectionPower
end Q484.CompareFull
