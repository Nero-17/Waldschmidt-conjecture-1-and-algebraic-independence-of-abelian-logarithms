import Q484.Unnumbered.AllScale

namespace Q484.Tensor.U26
open Real Filter Asymptotics
open scoped Classical

noncomputable def exponent (m : ℝ) := ⌊(19/20 : ℝ) * (log m / log 2)⌋₊
noncomputable def cutoff (m : ℝ) := ⌊m ^ (9/10 : ℝ)⌋₊

def exceptional (m : ℝ) (z : ℤ) : Prop :=
  z = 0 ∨ z = 1 ∨ z = -((2 : ℤ)^exponent m) ∨
  ∃ a : ℕ, 0 < a ∧ (a : ℤ) ∣ (2 : ℤ)^exponent m ∧
    ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (cutoff m : ℤ)

theorem cover (m : ℝ) (z : ℤ) (u₁ u₂ u₃ u₄ u₅ : ℤ)
    (H : ℤ) (hH : H+1 = (2 : ℤ)^exponent m)
    (h₂ : |u₂| ≤ (cutoff m : ℤ)) (h₅ : |u₅| ≤ (cutoff m : ℤ))
    (h₄ : |u₄| < |H|)
    (hn : ¬ (u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0 ∧ u₄ = 0 ∧ u₅ = 0))
    (he : z*u₁ = (H+1+z)*u₂) (hf : z*(H*u₃+u₄) = (H+1+z)*u₅) :
    exceptional m z := by
  by_cases hz : z = 0
  · exact Or.inl hz
  obtain ⟨a,ha,hv⟩ := sepTailBound hz h₂ h₅ h₄ hn he hf
  rw [hH] at ha
  have hp : 0 < a := Nat.pos_of_ne_zero (by
    intro h
    subst a
    rw [Nat.cast_zero, zero_dvd_iff] at ha
    exact (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) ha)
  exact Or.inr (Or.inr (Or.inr ⟨a,hp,ha,hv⟩))

private theorem tail {m : ℝ} {z : ℤ} (hz : z ≠ 0) (ho : z ≠ 1)
    (hs : z ≠ -((2 : ℤ)^exponent m)) (h : exceptional m z) :
    ∃ a : ℕ, (a : ℤ) ∣ (2 : ℤ)^exponent m ∧
      ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (cutoff m : ℤ) := by
  unfold exceptional at h
  obtain ⟨a,_,ha,hv⟩ := ((h.resolve_left hz).resolve_left ho).resolve_left hs
  exact ⟨a,ha,hv⟩

theorem count (m : ℝ) (grid : Finset ℤ) :
    (grid.filter (exceptional m)).card ≤ (exponent m + 1)*(2*cutoff m+1)+3 := by
  have h := sepAllScaleCount grid (fun z (_ : Unit) => exceptional m z)
    ((2 : ℤ)^exponent m - 1) (cutoff m) (exponent m) (sub_add_cancel _ _)
    (by
      intro z _ hz ho hs _ he
      rw [sub_add_cancel]
      refine tail (m := m) hz ho ?_ he
      intro heq; apply hs; rw [heq]; ring)
  simpa using h

-- Specialize m to the sequence of u26_approx without choosing a second sequence.
theorem negligible {m : ℕ → ℕ} (hm : Tendsto (fun t => (m t : ℝ)) atTop atTop)
    (grid : ℕ → Finset ℤ) :
    (fun t => ((grid t).filter (exceptional (m t))).card : ℕ → ℝ)
      =o[atTop] (fun t => (m t : ℝ)) := by
  have h := sepAllScale hm grid (fun t z (_ : Unit) => exceptional (m t) z)
    (Eventually.of_forall fun t _ _ hz ho hs _ he => tail (m := m t) hz ho hs he)
  simpa using h

theorem count_bound (m : ℝ) (hm : 2 ≤ m) (grid : Finset ℤ) :
    ((grid.filter (exceptional m)).card : ℝ) ≤
      (12 / log 2) * (m ^ (9/10 : ℝ) * log m) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) hm
  have hx : 0 < log m := hp.trans_le hl
  have hm' : 1 ≤ m := by linarith
  have hk : (exponent m : ℝ) + 1 ≤ (2 / log 2) * log m := by
    have hf : (exponent m : ℝ) ≤ (19/20 : ℝ) * (log m / log 2) :=
      Nat.floor_le (by positivity)
    apply (add_le_add_left hf 1).trans
    field_simp
    <;> linarith
  have hr : (cutoff m : ℝ) ≤ m ^ (9/10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hu : 1 ≤ m ^ (9/10 : ℝ) := Real.one_le_rpow hm' (by norm_num)
  have h := count m grid
  have hc : ((grid.filter (exceptional m)).card : ℝ) ≤
      ((exponent m : ℝ)+1)*(2*(cutoff m : ℝ)+1)+3 := by exact_mod_cast h
  calc
    _ ≤ ((exponent m : ℝ)+1)*(6*m ^ (9/10 : ℝ)) := by
      have ht := mul_le_mul_of_nonneg_left
        (show 2*(cutoff m : ℝ)+1+3 ≤ 6*m ^ (9/10 : ℝ) by linarith)
        (show 0 ≤ (exponent m : ℝ)+1 by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) (exponent m)]
    _ ≤ (2 / log 2) * log m * (6*m ^ (9/10 : ℝ)) :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    _ = _ := by ring

end Q484.Tensor.U26
