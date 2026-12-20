import Mathlib

namespace Q484.Height
open scoped Classical

theorem rankStopSigmaParity (v : ℤ × ℤ) :
    (-1 : ℂ) ^ (v.1 + v.2 + v.1*v.2) = if (∃ w : ℤ × ℤ, w+w=v) then 1 else -1 := by
  obtain ⟨a,b⟩ := v
  have hh : (∃ w : ℤ × ℤ, w+w=(a,b)) ↔ Even a ∧ Even b := by
    constructor
    · rintro ⟨⟨x,y⟩,h⟩
      change (x+x,y+y) = (a,b) at h
      cases h
      exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    · rintro ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
      exact ⟨(x,y),rfl⟩
  simp only [hh]
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [ite_eq_left ⟨ha,hb⟩]
    exact ((ha.add hb).add (ha.mul_right b)).neg_one_zpow
  · rw [ite_eq_right (fun h => (Int.not_even_iff_odd.mpr hb) h.2)]
    exact ((ha.add_odd hb).add_even (ha.mul_right b)).neg_one_zpow
  · rw [ite_eq_right (fun h => (Int.not_even_iff_odd.mpr ha) h.1)]
    exact ((ha.add_even hb).add_even (hb.mul_left a)).neg_one_zpow
  · rw [ite_eq_right (fun h => (Int.not_even_iff_odd.mpr ha) h.1)]
    exact ((ha.add_odd hb).add_odd (ha.mul hb)).neg_one_zpow
#print axioms rankStopSigmaParity
end Q484.Height

