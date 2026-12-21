import N28CommonDisk

namespace Q484.N28
variable {K : Type*} [NormedField K]

noncomputable def localFrame (a z : K) (f df g dg : ℕ → K) : Matrix (Fin 2) (Fin 2) K :=
  !![(∑' n : ℕ, f n * (z-a)^n), (∑' n : ℕ, g n * (z-a)^n);
     (∑' n : ℕ, df n * (z-a)^n), (∑' n : ℕ, dg n * (z-a)^n)]

theorem centerValue (a : K) (u : ℕ → K) :
    (∑' n : ℕ, u n * (a-a)^n) = u 0 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem regularOfUnit {u a : K} (h : ‖longDisc u a‖ = 1) :
    u ≠ 0 ∧ a ≠ 0 ∧ a ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    simp [longDisc, hz] at h
  · intro hz
    simp [longDisc, hz] at h
  · intro hz
    simp [longDisc, hz] at h

variable [CharZero K] [CompleteSpace K]

def InitializedDisk (a e u r s t : K) : Prop :=
  ∃ (f df g dg : ℕ → K) (ρ : ℝ), LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
    localFrame a a f df g dg = !![1, 0; e, 1] ∧ 0 < ρ ∧
    ∀ z : K, ‖z-a‖ < ρ → z ≠ 0 ∧ z ≠ 1 ∧
      (∀ v ∈ [f, df, g, dg], Summable (fun n : ℕ => v n * (z-a)^n)) ∧
      (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
        ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1) ∧ ‖longDisc u z‖ = 1

theorem initializedDisk (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {p : ℕ} [Fact p.Prime]
    (hnorm : ∀ m : ℕ, m ≠ 0 → ‖(m : K)‖ = ‖(p : K)‖ ^ multiplicity p m)
    (a e u r s t : K) (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDisc u a‖ = 1) : InitializedDisk a e u r s t := by
  obtain ⟨_, h0, h1⟩ := regularOfUnit hunit
  obtain ⟨f, df, g, dg, ρ, hf, hg, hf0, hg0, hdf, hdg, hρ, hall⟩ :=
    commonLegendreDisk ultra hnorm h0 h1 e u r s t hint hunit
  refine ⟨f, df, g, dg, ρ, hf, hg, ?_, hρ, ?_⟩
  · simp only [localFrame, centerValue, hf0, hg0, hdf, hdg]
  · intro z hz
    have h := hall z hz
    obtain ⟨_, hz0, hz1⟩ := regularOfUnit h.2.2
    exact ⟨hz0, hz1, h⟩

end Q484.N28
