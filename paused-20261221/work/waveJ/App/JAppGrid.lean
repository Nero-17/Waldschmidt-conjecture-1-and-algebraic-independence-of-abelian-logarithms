import JAppPass

namespace Q484.Unnumbered20
open Q484.Tensor Filter
open scoped Classical

/-- The integer grid 0,...,m-1 in the polynomially bounded family of Appendix A. -/
def initialIntegerGrid (m : ℕ) : Finset ℤ :=
  Finset.map (⟨fun n : ℕ => (n : ℤ), by
    intro a b h
    change (a : ℤ) = (b : ℤ) at h
    exact Int.ofNat_inj.mp h⟩ : ℕ ↪ ℤ) (Finset.range m)

theorem initialIntegerGrid_card (m : ℕ) : (initialIntegerGrid m).card = m := by
  rw [initialIntegerGrid, Finset.card_map, Finset.card_range]

theorem initialIntegerGrid_bounds {m : ℕ} {z : ℤ} (hz : z ∈ initialIntegerGrid m) :
    0 ≤ z ∧ z < (m : ℤ) ∧ |(z : ℝ)| ≤ (m : ℝ)^1 := by
  obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hz
  change 0 ≤ (n : ℤ) ∧ (n : ℤ) < (m : ℤ) ∧ |((n : ℤ) : ℝ)| ≤ (m : ℝ)^1
  have h := Finset.mem_range.mp hn
  refine ⟨by positivity, by exact_mod_cast h, ?_⟩
  rw [Int.cast_natCast, Nat.abs_cast, pow_one]
  exact_mod_cast h.le

theorem initialGridAvoidPass {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ], ∃ z : ℕ → ℤ,
        ∀ᶠ t in atTop, 0 ≤ z t ∧ z t < (m t : ℤ) ∧
          ¬ appASamplePass κ (m t) (z t) := by
  obtain ⟨m, hm, hcop, hall⟩ := commonGridAvoidPass hp
  refine ⟨m, hm, hcop, ?_⟩
  intro κ _ _
  obtain ⟨z, hz⟩ := hall κ 1 (fun t => initialIntegerGrid (m t))
    (Eventually.of_forall fun _ _ h => (initialIntegerGrid_bounds h).2.2)
    1 one_pos (Eventually.of_forall fun t => by simp [initialIntegerGrid_card])
  refine ⟨z, ?_⟩
  filter_upwards [hz] with t ht
  have hb := initialIntegerGrid_bounds ht.1
  exact ⟨hb.1, hb.2.1, ht.2⟩

#print axioms initialGridAvoidPass
end Q484.Unnumbered20
