import Q484.HeightFull.VectorChordIdentity

namespace Q484.Height.MarkedProjection

theorem vectorChordKernel {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (s : A → G) (i : ℂ →+ G) (π : G →+ A) (hi : Function.Injective i)
    (vert : ∀ c, π (i c) = 0) (proj : ∀ a, π (s a) = a)
    (kernel : ∀ x, π x = 0 → ∃ c, i c = x) :
    ∃ T : G → ℂ, (∀ x, π x = 0 → i (T x) = x) ∧
      (∀ x, T (-x) = -T x) ∧ ∀ x c, T (x + i c) = T x + c := by
  have lift : ∀ x, ∃ c, i c = x - s (π x) := by
    intro x
    apply kernel
    rw [map_sub,proj,sub_self]
  choose b hb using lift
  have tr (x : G) (c : ℂ) : b (x + i c) = b x + c := by
    apply hi
    rw [hb,map_add,vert,add_zero,map_add,hb]
    abel
  let T := fun x => (b x - b (-x)) / 2
  have shift (x : G) (c : ℂ) : T (x + i c) = T x + c := by
    unfold T
    rw [tr,show -(x + i c) = -x + i (-c) by rw [map_neg]; abel,tr]
    ring
  refine ⟨T,?_,?_,shift⟩
  · intro x hx
    obtain ⟨c,rfl⟩ := kernel x hx
    have h0 : T 0 = 0 := by simp [T]
    have h := shift 0 c
    rw [zero_add,h0,zero_add] at h
    rw [h]
  · intro x
    unfold T
    rw [neg_neg]
    ring

#print axioms vectorChordKernel
end Q484.Height.MarkedProjection

