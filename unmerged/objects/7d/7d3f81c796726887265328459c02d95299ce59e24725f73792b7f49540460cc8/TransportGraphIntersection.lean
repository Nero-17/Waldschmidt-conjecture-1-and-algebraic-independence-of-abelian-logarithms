import Q484.CrystalFull.TransportGraphOverlap

namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1500000

theorem transport_intersection_right (V : Subalgebra k K) (x y t : K) (c : k)
    (h : t = y - algebraMap k K c) (nt : t ≠ 0) (hx : x/t ∈ V) :
    Algebra.adjoin k ({x,y} : Set K) ⊔ V = transportOpen V t⁻¹ := by
  let R := Algebra.adjoin k ({x,y} : Set K)
  let T := transportOpen V t⁻¹
  have vt : V ≤ T := le_sup_left
  apply le_antisymm
  · apply sup_le _ vt
    have ht : t ∈ T := by simpa only [inv_inv] using transport_open_inv V t⁻¹
    apply Algebra.adjoin_le
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|he
    · change a ∈ T
      simpa only [div_mul_cancel₀ _ nt] using T.mul_mem (vt hx) ht
    obtain rfl := Set.mem_singleton_iff.mp he
    change a ∈ T
    simpa only [h,sub_add_cancel] using T.add_mem ht (T.algebraMap_mem c)
  · apply transport_open_le le_sup_right
    rw [inv_inv,h]
    exact (show R ≤ R ⊔ V from le_sup_left) (R.sub_mem
      (show y ∈ R from Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c))

theorem transport_intersection_left (R V : Subalgebra k K) (a d : K)
    (ha : a ∈ R) (hd : d ∈ R) (na : a ≠ 0) (nd : d ≠ 0)
    (e : R ⊔ V = transportOpen R a) :
    transportOpen R d ⊔ V = transportOpen R (a*d) := by
  let T := transportOpen R (a*d)
  let H := transportOpen R d ⊔ V
  have rt : R ≤ T := le_sup_left
  have rh : R ≤ H := le_sup_left.trans le_sup_left
  apply le_antisymm
  · apply sup_le
    · apply transport_open_le rt
      exact transport_open_mem (mul_ne_zero na nd)
        (by rw [mul_assoc,mul_inv_cancel₀ nd,mul_one]; exact ha)
    · have sub : V ≤ transportOpen R a := by rw [← e]; exact le_sup_right
      apply sub.trans
      apply transport_open_le rt
      exact transport_open_mem (mul_ne_zero na nd)
        (by rw [mul_comm a d,mul_assoc,mul_inv_cancel₀ na,mul_one]; exact hd)
  · apply transport_open_le rh
    have sub : transportOpen R a ≤ H := by rw [← e]; exact sup_le rh le_sup_right
    rw [mul_inv_rev]
    exact H.mul_mem ((show transportOpen R d ≤ H from le_sup_left) (transport_open_inv R d))
      (sub (transport_open_inv R a))

end Q484.Crystal

