import Mathlib

namespace Q484

theorem fwTranslatedCRTPoint {K ι σ : Type*} [Field K]
    (emb : σ → K →+* ℂ) (radius : σ → ℝ)
    (localMod : ι → AddSubgroup K) (target : ι → K)
    (I : AddSubgroup K) (incl : ∀ i, I ≤ localMod i)
    (d y : K) (hd : d ≠ 0)
    (crt : ∀ i, ∃ u ∈ localMod i, y - d * target i = d * u)
    (approx : ∃ z ∈ I, ∀ s, ‖emb s z - (-emb s (y / d))‖ ≤ radius s) :
    ∃ x : K, (∀ i, x - target i ∈ localMod i) ∧
      ∀ s, ‖emb s x‖ ≤ radius s := by
  obtain ⟨z, hz, bound⟩ := approx
  refine ⟨z + y / d, ?_, ?_⟩
  · intro i
    obtain ⟨u, hu, he⟩ := crt i
    have hy : y / d = u + target i := by
      apply (div_eq_iff hd).2
      rw [add_mul, mul_comm u d, mul_comm (target i) d]
      exact sub_eq_iff_eq_add.mp he
    rw [hy, ← add_assoc, add_sub_cancel_right]
    exact (localMod i).add_mem (incl i hz) hu
  · intro s
    rw [map_add]
    simpa only [sub_neg_eq_add] using bound s

end Q484
