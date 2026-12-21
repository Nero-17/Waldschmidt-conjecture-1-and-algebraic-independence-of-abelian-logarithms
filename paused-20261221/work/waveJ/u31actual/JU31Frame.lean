import Q484.Unnumbered.AppBExec00Price

namespace Q484.Unnumbered
open Real Filter Asymptotics Q484.Spectral

/- ATG (15.1), (15.2) and the exact frame identity, entry by entry. -/
theorem u31_frame_entry {E : ℕ} (hE : 0 < E)
    {target C Z accelerated F : ℝ} (frame : Z = target + F)
    (first : ∃ a : ℤ, |Z - accelerated - C - (2:ℝ)^(100*E) * a| ≤
      1/(2:ℝ)^(100*E))
    (second : ∃ b : ℤ, |F - accelerated - (2:ℝ)^(20*E) * b| ≤
      1/(2:ℝ)^(19*E)) :
    ∃ a : ℤ, |target - C - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(18*E) := by
  obtain ⟨a, ha⟩ := first
  obtain ⟨b, hb⟩ := second
  refine ⟨(2:ℤ)^(80*E) * a - b, ?_⟩
  push_cast
  have heq : target - C - (2:ℝ)^(20*E) * (2^(80*E) * (a:ℝ) - b) =
      (Z - accelerated - C - (2:ℝ)^(100*E) * a) -
        (F - accelerated - (2:ℝ)^(20*E) * b) := by
    rw [frame, show 100*E = 20*E + 80*E by omega, pow_add]
    ring
  rw [heq]
  have mono : ∀ m : ℕ, 18*E+1 ≤ m →
      1/(2:ℝ)^m ≤ 1/(2:ℝ)^(18*E+1) := by
    intro m hm
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hm)
  refine (abs_sub _ _).trans ((add_le_add (ha.trans (mono _ (by omega)))
    (hb.trans (mono _ (by omega)))).trans ?_)
  rw [pow_succ]
  apply le_of_eq
  field_simp
  <;> ring

theorem u31_frame_contradiction {ι : Type*} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (frames : ∃ᶠ i in l, ∃ C Z accelerated F :
        Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z = 1 + F ∧
      (∀ u v, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C u v = a) ∧
      (∀ u v, ∃ a : ℤ, |Z u v - accelerated u v - C u v -
        (2:ℝ)^(100*E i) * a| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (∀ u v, ∃ b : ℤ, |F u v - accelerated u v -
        (2:ℝ)^(20*E i) * b| ≤ 1/(2:ℝ)^(19*E i)) ∧
      (C ≠ 0 → sSup (Set.range (fun q : RealSpectrumN6 =>
        2 * (log (q.value C) / log 2))) ≤ 2 * (E i : ℝ) - δ * E i / 2)) :
    False := by
  apply appBExec00Price h E B hh r hr he k K hb hd
  refine (frames.and_eventually he).mono ?_
  rintro i ⟨⟨C, Z, accelerated, F, frame, den, first, second, save⟩, hi⟩
  have hpos : (0:ℝ) < E i := hi.symm ▸ Real.rpow_pos_of_pos (by norm_num) _
  have hp : 0 < E i := by exact_mod_cast hpos
  refine ⟨C, den, ?_, save⟩
  intro u v
  exact u31_frame_entry hp (Z := Z u v) (F := F u v)
    (accelerated := accelerated u v) (by rw [frame, Matrix.add_apply])
    (first u v) (second u v)

#print axioms u31_frame_entry
#print axioms u31_frame_contradiction
end Q484.Unnumbered
