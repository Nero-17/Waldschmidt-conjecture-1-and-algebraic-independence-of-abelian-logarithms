import Mathlib
namespace Q484.Native1421
open scoped Classical

theorem hpZeroFiber_card {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (π : G →+ H) (hπ : Function.Surjective π) :
    (Finset.univ.filter (fun x : G => π x = 0)).card * Fintype.card H = Fintype.card G := by
  classical
  choose s hs using hπ
  let Z := Finset.univ.filter (fun x : G => π x = 0)
  let e : (↥Z × H) ≃ G :=
    { toFun := fun p => p.1.val + s p.2
      invFun := fun x => (⟨x - s (π x),by simp [Z,hs]⟩,π x)
      left_inv := by
        rintro ⟨⟨x,hx⟩,y⟩
        have hz : π x = 0 := (Finset.mem_filter.mp hx).2
        apply Prod.ext
        · apply Subtype.ext
          change x + s y - s (π (x + s y)) = x
          rw [map_add,hz,zero_add,hs,add_sub_cancel_right]
        · change π (x + s y) = y
          rw [map_add,hz,zero_add,hs]
      right_inv := by
        intro x
        exact sub_add_cancel x (s (π x)) }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod,Fintype.card_coe] at h
  exact h

theorem hpOmitted_relabel {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (r N : ℕ) (hH : Fintype.card H = N^2)
    (π : Fin (r+2) → G →+ H) (hπ : ∀ i, Function.Surjective (π i))
    (e : G ≃+ G) :
    (Finset.univ.filter (fun x : G => ∃ i, π i (e x) = 0)).card * N^2 ≤
      (r+2) * Fintype.card G := by
  classical
  let S := fun i => Finset.univ.filter (fun x : G => π i (e x) = 0)
  have hu : Finset.univ.filter (fun x : G => ∃ i, π i (e x) = 0) =
      Finset.univ.biUnion S := by
    ext x
    simp [S]
  have hs (i : Fin (r+2)) : (S i).card * N^2 = Fintype.card G := by
    rw [← hH]
    exact hpZeroFiber_card ((π i).comp e.toAddMonoidHom) ((hπ i).comp e.surjective)
  rw [hu]
  calc
    _ ≤ (∑ i, (S i).card) * N^2 :=
      Nat.mul_le_mul_right _ (Finset.card_biUnion_le)
    _ = _ := by rw [Finset.sum_mul]; simp [hs]

#print axioms hpOmitted_relabel
end Q484.Native1421
