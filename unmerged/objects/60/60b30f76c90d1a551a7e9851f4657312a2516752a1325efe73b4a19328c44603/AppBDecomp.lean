import Mathlib

namespace Q484.Unnumbered

/-- ATG (15.1), (15.2) and the controller identity, specialized to the two terminals. -/
theorem modular_plane_decomp {E B d : ℕ} (he : 0 < E)
    (Z W F C G L : Matrix (Fin d) (Fin d) ℝ)
    (hz : Z = 1 + F) (hfirst : Z - W = C + G + L)
    (hC : ∀ i j, ∃ a : ℤ, (2:ℝ)^B * C i j = a)
    (hG : ∀ i j, ∃ a : ℤ, G i j = (2:ℝ)^(100*E) * a)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(100*E))
    (hsecond : ∀ i j, ∃ a : ℤ, |F i j - W i j - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(19*E)) :
    ∃ G' L' : Matrix (Fin d) (Fin d) ℝ, 1 = C + G' + L' ∧
      (∀ i j, ∃ a : ℤ, (2:ℝ)^B * C i j = a) ∧
      (∀ i j, ∃ a : ℤ, G' i j = (2:ℝ)^(4*E) * a) ∧
      (∀ i j, |L' i j| ≤ 1/(2:ℝ)^(4*E)) := by
  choose a ha using hsecond
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (2:ℝ)^(20*E) * a i j
  refine ⟨G - M, L - (F - W - M), ?_, hC, ?_, ?_⟩
  · calc
      1 = Z - W - (F - W) := by rw [hz]; abel
      _ = _ := by rw [hfirst]; abel
  · intro i j
    obtain ⟨b, hb⟩ := hG i j
    refine ⟨2^(96*E) * b - 2^(16*E) * a i j, ?_⟩
    rw [Matrix.sub_apply, hb]
    change _ - (2:ℝ)^(20*E) * a i j = _
    push_cast
    rw [show 100*E = 4*E + 96*E by omega, show 20*E = 4*E + 16*E by omega,
      pow_add, pow_add]
    ring
  · intro i j
    rw [Matrix.sub_apply]
    apply (abs_sub _ _).trans
    have hl := add_le_add (hL i j) (ha i j)
    refine hl.trans ?_
    have hp : (1:ℝ) ≤ 2 := by norm_num
    have h₁ := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(4*E+1))
      (pow_le_pow_right₀ hp (show 4*E+1 ≤ 100*E by omega))
    have h₂ := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(4*E+1))
      (pow_le_pow_right₀ hp (show 4*E+1 ≤ 19*E by omega))
    refine (add_le_add h₁ h₂).trans ?_
    rw [pow_succ]
    field_simp
    <;> norm_num

end Q484.Unnumbered

#print axioms Q484.Unnumbered.modular_plane_decomp
