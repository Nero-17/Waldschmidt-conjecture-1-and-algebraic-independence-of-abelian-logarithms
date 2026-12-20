import Q484.SingleCrystal.PairMaskBlocksN6

namespace Q484.HeightGrid
open scoped Classical

def pairSaturatedN6 {G V W : Type} [AddGroup G]
    (accept : V × W → G → Prop) (offset : V × W → G)
    (a : V × W) (z : G) : Prop :=
  ∀ w, accept (a.1,w) (z - offset a + offset (a.1,w))

theorem pairMaskTranslateN6 {G V W B Label : Type} [AddGroup G] [Fintype G]
    [DecidableEq G] [Fintype B]
    (label : G → Label) (j₀ : B → Label)
    (rows : B → Finset G) (miss : Finset G)
    (fixed : ∀ b x, x ∈ rows b → label x = j₀ b)
    (partition : ∀ i b, i ≠ b → j₀ i = j₀ b → Disjoint (rows i) (rows b))
    (covers : ∀ x, x ∈ miss ∨ ∃ b, x ∈ rows b)
    (accept : V × W → G → Prop) (offset : V × W → G)
    (perm : V × W → Equiv.Perm G) (act : ∀ a y, perm a y = y + offset a)
    (count : ℕ) {R : ℝ} (hR : 0 < R)
    (hm : 2 * (miss.card:ℝ) * R^31 ≤ Fintype.card G)
    (hlength : ∀ b, 2 * (count:ℝ) * R^31 ≤ (rows b).card)
    (sparse : ∀ v b, ∃ exceptions : Finset G, exceptions.card ≤ count ∧
      ∀ x ∈ rows b, ∀ w, ¬ accept (v,w) (perm (v,w) x) → x ∈ exceptions) :
    (∀ a z, pairSaturatedN6 accept offset a z → accept a z) ∧
    (∀ v w u z, ¬ pairSaturatedN6 accept offset (v,w) z →
      ¬ pairSaturatedN6 accept offset (v,u) (z - offset (v,w) + offset (v,u))) ∧
    ∀ v w, ((Finset.univ.filter fun y =>
      ¬ pairSaturatedN6 accept offset (v,w) (perm (v,w) y)).card:ℝ) * R^31 ≤ Fintype.card G := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro ⟨v,w⟩ z h
    simpa using h w
  · intro v w u z h hu
    apply h
    intro t
    simpa using hu t
  · let proximity : V → W → G → WithTop ℝ := fun v w y =>
      if accept (v,w) (perm (v,w) y) then 0 else ⊤
    have hs : ∀ v b, ∃ exceptions : Finset G, exceptions.card ≤ count ∧
        ∀ x ∈ rows b, ∀ w, ((0:ℝ) : WithTop ℝ) < proximity v w x → x ∈ exceptions := by
      intro v b
      obtain ⟨e,he,h⟩ := sparse v b
      refine ⟨e,he,?_⟩
      intro x hx w hw
      exact h x hx w fun ha => by simp [proximity,ha] at hw
    obtain ⟨mask,fit,n,hn,hsize⟩ := pairMaskBlocksN6 Unit label j₀ rows miss fixed partition
      covers (fun _ => 0) proximity count hR hm hlength hs
    intro v w
    have sub : (Finset.univ.filter fun y =>
        ¬ pairSaturatedN6 accept offset (v,w) (perm (v,w) y)) ⊆ mask v := by
      intro y hy
      by_contra h
      apply (Finset.mem_filter.mp hy).2
      intro u
      rw [act,add_sub_cancel_right,← act]
      by_contra hu
      exact h (fit v u y (by simp [proximity,hu]))
    have bound : (mask v).card ≤ n := by simpa using hn v
    have hn' : (n:ℝ)*R^31 ≤ Fintype.card G := by simpa using hsize
    apply le_trans _ hn'
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card sub).trans bound)
      (by positivity)

#print axioms pairMaskTranslateN6
end Q484.HeightGrid
