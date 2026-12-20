import Q484.SingleCrystal.PairGuardUnionN6

namespace Q484.JointCrystal
open scoped Classical

theorem pairMaskBoundaryN7 {X B V W : Type} [Fintype X] [DecidableEq X] [Fintype B]
    (rows : B → Finset X) (miss : Finset X)
    (width depth fibers : B → ℕ)
    (point : V → ∀ b, Fin (fibers b) → ℕ → X)
    (shift : V → W → B → ℤ)
    (bounded : ∀ v w b, -(depth b : ℤ) ≤ shift v w b ∧ shift v w b ≤ (depth b : ℤ))
    (reject : V → W → X → Prop)
    (cross : ∀ v w x, reject v w x → x ∈ miss ∨
      ∃ b i (j : ℕ), j < width b ∧ x = point v b i j ∧
        ((j : ℤ) + shift v w b < 0 ∨ (width b : ℤ) ≤ (j : ℤ) + shift v w b))
    (total : ∑ b, (rows b).card ≤ Fintype.card X)
    {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card X)
    (hb : ∀ b, 2 * ((fibers b * (2 * depth b) : ℕ):ℝ) * R^31 ≤ (rows b).card) :
    ∃ mask : V → Finset X, (∀ v w x, reject v w x → x ∈ mask v) ∧
      ∀ v, ((mask v).card:ℝ) * R^31 ≤ Fintype.card X := by
  let edge := fun (v : V) (b : B) (a : Fin (fibers b) × Fin 2 × Fin (depth b)) =>
    point v b a.1 (if a.2.1.val = 0 then a.2.2.val else width b - 1 - a.2.2.val)
  let bad := fun v b => Finset.univ.image (edge v b)
  apply Q484.HeightGrid.pairGuardUnionN6 rows bad miss reject _ total hR hm
  · intro v b
    have h : (bad v b).card ≤ fibers b * (2 * depth b) := by
      unfold bad
      exact Finset.card_image_le.trans (by simp [Fintype.card_prod])
    exact le_trans (by gcongr) (hb b)
  · intro v w x hx
    rcases cross v w x hx with h | ⟨b,i,j,hj,rfl,h⟩
    · exact Or.inl h
    right
    refine ⟨b, Finset.mem_image.mpr ?_⟩
    obtain ⟨lo,hi⟩ := bounded v w b
    rcases h with h | h
    · exact ⟨(i,0,⟨j,by omega⟩),Finset.mem_univ _,rfl⟩
    · refine ⟨(i,1,⟨width b - 1 - j,by omega⟩),Finset.mem_univ _,?_⟩
      change point v b i (width b - 1 - (width b - 1 - j)) = point v b i j
      rw [show width b - 1 - (width b - 1 - j) = j by omega]

#print axioms pairMaskBoundaryN7
end Q484.JointCrystal
