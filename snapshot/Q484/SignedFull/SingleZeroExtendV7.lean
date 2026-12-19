import Q484.Scales.Avoidance

namespace Q484.Stopping
open scoped Classical

theorem singleZeroExtendV7 {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (s : A → B) (r : B → A) (hr : Function.LeftInverse r s)
    (e : A) (h : B → ℂ)
    (C : ℤ → Submodule ℤ (A → ℤ)) (C' : ℤ → Submodule ℤ (B → ℤ))
    (pool : Finset ℤ)
    (hc : ∀ l ∈ pool, ∀ v ∈ C' l, (fun a => v (s a)) ∈ C l)
    (q : ℕ) (N : ℤ) (hN : 0 < N) (R : ℝ)
    (ha : ∀ a : B → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
      (∀ v : B → ℤ, (q : ℤ) ∣ v (s e) → (∀ l ∈ pool, v ∈ C' l) →
        N ∣ ∑ i, a i * v i) → R ≤ ‖integralForm ℂ a h‖) :
    ∀ a : A → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
      (∀ v : A → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ pool, v ∈ C l) →
        N ∣ ∑ i, a i * v i) → R ≤ ‖integralForm ℂ a (fun i => h (s i))‖ := by
  intro a hne hb hdiv
  let f := fun i : B => if s (r i) = i then a (r i) else 0
  have recover (i : A) : f (s i) = a i := by simp [f, hr i]
  have pair (K : Type) [CommRing K] (v : B → K) :
      (∑ i, (f i : K) * v i) = ∑ i, (a i : K) * v (s i) := by
    trans ∑ i ∈ Finset.univ.image s, (f i : K) * v i
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hn
      have ne : s (r i) ≠ i := fun eq =>
        hn (Finset.mem_image.mpr ⟨r i, Finset.mem_univ _, eq⟩)
      simp [f,ne]
    · rw [Finset.sum_image hr.injective.injOn]
      exact Finset.sum_congr rfl fun i _ => by rw [recover]
  have ev : integralForm ℂ f h = integralForm ℂ a (fun i => h (s i)) := pair ℂ h
  rw [← ev]
  refine ha f ?_ ?_ ?_
  · intro hz
    exact hne (funext fun i => (recover i).symm.trans (congrFun hz (s i)))
  · intro i
    unfold f
    split
    · exact hb _
    · simpa only [abs_zero] using hN
  · intro v hq hv
    have e' : (∑ i, f i * v i) = ∑ i, a i * v (s i) := by
      simpa only [Int.cast_id] using pair ℤ v
    rw [e']
    exact hdiv (fun i => v (s i)) hq (fun l hl => hc l hl v (hv l hl))

#print axioms singleZeroExtendV7
end Q484.Stopping
