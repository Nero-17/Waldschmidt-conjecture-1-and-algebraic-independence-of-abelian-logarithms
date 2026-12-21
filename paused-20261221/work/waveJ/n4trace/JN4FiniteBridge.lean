import Mathlib

namespace Q484.N4

/-- Convert the entrywise local tensor approximation to the three inputs
    hA, ht and hfit of TraceFull.onePlaceObstruction. -/
theorem finite_power_witness {F V R C L : Type*} [Field F] [Fintype L]
    (places : Finset V) (K : ↥places → Type*) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (coeff : ∀ v, L → K v)
    (original : Matrix R C F) (sample : ↥places → L → Matrix R C F)
    (t : ℕ) (scale : ℝ)
    (h : ∀ (v : ↥places) (j : Fin t → R × C),
      ‖(∏ k, embed v (original (j k).1 (j k).2)) -
        ∑ i, coeff v i * ∏ k, embed v (sample v i (j k).1 (j k).2)‖ ≤
          (2 : ℝ) ^ (-scale)) :
    ∃ (originPower : ((Fin t → R) × (Fin t → C)) → F)
      (T : V → L → ((Fin t → R) × (Fin t → C)) → F),
      (∀ j, originPower j = ∏ k, original (j.1 k) (j.2 k)) ∧
      (∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k)) ∧
      (∀ (v : ↥places) j,
        ‖embed v (originPower j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
          (2 : ℝ) ^ (-scale)) := by
  classical
  let T : V → L → ((Fin t → R) × (Fin t → C)) → F := fun v i j =>
    if hv : v ∈ places then ∏ k, sample ⟨v,hv⟩ i (j.1 k) (j.2 k) else 0
  have ht : ∀ (v : ↥places) i (r : Fin t → R) (s : Fin t → C),
      T v.val i (r,s) = ∏ k, sample v i (r k) (s k) := by
    intro v i r s
    simp only [T, dif_pos v.property]
  refine ⟨fun j => ∏ k, original (j.1 k) (j.2 k), T, fun _ => rfl, ht, ?_⟩
  rintro v ⟨r,s⟩
  simpa only [ht v, map_prod] using h v (fun k => (r k, s k))

end Q484.N4
