import U31_frame
import Q484.Unnumbered.AppBExec00Reduce
namespace Q484.Unnumbered

theorem u31_reduce {E : ℕ} (hE : 0 < E) (bound : ℝ)
    (Z A F C G L : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (frame : Z = 1 + F) (eq : Z - A = C + G + L)
    (den : ∀ i j, ∃ k : ℕ, (k : ℝ) ≤ bound ∧ ∃ t : ℤ, (2:ℝ)^k * C i j = t)
    (hG : ∀ i j, ∃ t : ℤ, G i j = (2:ℝ)^(100*E) * t)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(100*E))
    (sel : ∀ i j, ∃ t : ℤ, |F i j - A i j - (2:ℝ)^(20*E) * t| ≤ 1/(2:ℝ)^(19*E)) :
    (∀ i j, ∃ t : ℤ, (2:ℝ)^⌊bound⌋₊ * C i j = t) ∧
    ∃ G' L' : Matrix (Fin (2^E)) (Fin (2^E)) ℝ, 1 = C + G' + L' ∧
      (∀ i j, ∃ t : ℤ, G' i j = (2:ℝ)^(4*E) * t) ∧
      (∀ i j, |L' i j| ≤ 1/(2:ℝ)^(4*E)) := by
  constructor
  · intro i j
    obtain ⟨k,hk,t,ht⟩ := den i j
    have kle := Nat.le_floor hk
    refine ⟨(2:ℤ)^(⌊bound⌋₊-k)*t,?_⟩
    push_cast
    rw [← ht, ← mul_assoc, ← pow_add, Nat.sub_add_cancel kle]
  · apply appBExec00Reduce (E := E) C
    intro i j
    refine u31_frame_entry hE (Z := Z i j) (F := F i j) (accelerated := A i j)
      (by rw [frame,Matrix.add_apply]) ?_ (sel i j)
    obtain ⟨t,ht⟩ := hG i j
    refine ⟨t,?_⟩
    have entry := congrArg (fun M => M i j) eq
    simp only [Matrix.sub_apply,Matrix.add_apply] at entry
    rw [show Z i j - A i j - C i j - (2:ℝ)^(100*E)*t = L i j by rw [entry,ht]; ring]
    exact hL i j
#print axioms u31_reduce
end Q484.Unnumbered
