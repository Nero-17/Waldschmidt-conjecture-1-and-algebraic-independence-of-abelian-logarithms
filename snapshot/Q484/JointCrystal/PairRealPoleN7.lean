import Q484.JointCrystal.PairRealTubeN7
import Q484.HeightComplex.FrameManyGrid

namespace Q484.JointCrystal
open Q484.Height.MarkedProjection Q484.FourierCut Q484.Tubes
open scoped Classical

theorem pairRealPoleN7 {I : Type} [Fintype I] {d p : ℕ} (hd : 0 < d)
    (A : FrameForms (fun _ : I => Empty) d)
    (E : I → EllipticChart (fun _ : I => Empty))
    (hzero : ∀ i, (E i).S 0 = 0)
    (regular : ∃ v : Fin d → ℝ, ∀ i, (E i).S (A.z i (complexify v)) ≠ 0)
    (x : Fin p → Fin d → ℂ) :
    let h := fun a (y : Fin d → ℂ) => ∏ i,
      if (E i).S (A.z i (x a)) = 0 then A.z i y - A.z i (x a) else 1
    (∀ a y, h a y = 0 ↔ ∃ i, (E i).S (A.z i (x a)) = 0 ∧ A.z i y = A.z i (x a)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) [NeZero N] (η : ℝ),
      1 ≤ (W : ℝ) → C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ j, (siteTube N η {u | ‖h j (complexify u)‖ < η}).card * W ^ 40 ≤
        Fintype.card (Fin d → Fin N) := by
  intro h
  obtain ⟨v,hv⟩ := regular
  have hz (i : I) : A.z i (complexify v) ≠ 0 := by
    intro he
    apply hv i
    rw [he, hzero i]
  constructor
  · intro a y
    simp [h, Finset.prod_eq_zero_iff, ite_eq_iff, sub_eq_zero]
  have hs (a : Fin p) : ∃ (t : Fin d → ℂ) (b : I → (Fin d → ℂ) → ℂ),
      h a = (fun y => ∏ i, b i y) ∧
      ∀ i, b i = (fun _ => 1) ∨ b i = (fun y => A.z i y - A.z i t) := by
    refine ⟨x a, fun i y => if (E i).S (A.z i (x a)) = 0 then
      A.z i y - A.z i (x a) else 1, rfl, ?_⟩
    intro i
    by_cases hi : (E i).S (A.z i (x a)) = 0 <;> simp [hi]
  obtain ⟨c,C,hc,hC,ht⟩ := pairRealTubeN7 hd A.z v hz h hs
  refine ⟨c,C,hc,hC,?_⟩
  intro N W inst η hw hcw he hm
  exact (ht N W η hw hcw he hm).1

#print axioms pairRealPoleN7
end Q484.JointCrystal
