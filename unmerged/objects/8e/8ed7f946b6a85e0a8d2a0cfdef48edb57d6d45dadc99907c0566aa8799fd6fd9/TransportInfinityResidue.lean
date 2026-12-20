import Q484.Crystal.TraceRegular

namespace Q484.Crystal
open HahnSeries
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1700000

theorem transport_infinity_residue (f : K →ₐ[k] LaurentSeries k)
    (x z : K) (hx : 0 < (f x).order) (hz : 0 < (f z).order)
    (b : K) (hb : b ∈ Algebra.adjoin k ({x,z} : Set K)) :
    let S := Algebra.adjoin k ({x,z} : Set K)
    ∃ u v : S, b = algebraMap k K ((f b).coeff 0) + (u:K)*x + (v:K)*z := by
  intro S
  have mx : x ∈ S := Algebra.subset_adjoin (by simp)
  have mz : z ∈ S := Algebra.subset_adjoin (by simp)
  have reg : S ≤ traceRegular (fun _ : Unit => f) ∅ := by
    apply Algebra.adjoin_le
    intro t ht _ _
    rcases Set.mem_insert_iff.mp ht with rfl|h
    · exact hx.le
    obtain rfl := Set.mem_singleton_iff.mp h
    exact hz.le
  have van (u : S) (w : K) (hw : 0 < (f w).order) :
      (f (u:K)*f w).coeff 0 = 0 := by
    by_cases hu : f (u:K) = 0
    · rw [hu,zero_mul,coeff_zero]
    have nw : f w ≠ 0 := by intro e; rw [e,order_zero] at hw; omega
    apply coeff_eq_zero_of_lt_order
    rw [order_mul hu nw]
    exact add_pos_of_nonneg_of_pos (reg u.property () (by simp)) hw
  have aux (a : K) (ha : a ∈ Algebra.adjoin k ({x,z} : Set K)) :
      ∃ (c : k) (u v : S), a = algebraMap k K c + (u:K)*x + (v:K)*z := by
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl|h
      · exact ⟨0,1,0,by simp⟩
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ⟨0,0,1,by simp⟩
    · intro c
      exact ⟨c,0,0,by simp⟩
    · rintro a b _ _ ⟨c,u,v,h⟩ ⟨d,p,q,g⟩
      refine ⟨c+d,u+p,v+q,?_⟩
      rw [h,g,map_add,Subalgebra.coe_add,Subalgebra.coe_add]
      ring
    · rintro a b ha hb ⟨c,u,v,h⟩ ⟨d,p,q,g⟩
      refine ⟨c*d,⟨b*u.val+algebraMap k K c*p.val,
        S.add_mem (S.mul_mem hb u.property) (S.mul_mem (S.algebraMap_mem _) p.property)⟩,
        ⟨b*v.val+algebraMap k K c*q.val,
        S.add_mem (S.mul_mem hb v.property) (S.mul_mem (S.algebraMap_mem _) q.property)⟩,?_⟩
      simp only [map_mul]
      linear_combination b*h + algebraMap k K c*g
  obtain ⟨c,u,v,eq⟩ := aux b hb
  refine ⟨u,v,?_⟩
  rw [eq,map_add,map_add,map_mul,map_mul,HahnSeries.coeff_add,HahnSeries.coeff_add,
    van u x hx,van v z hz,f.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,
    coeff_single_same,add_zero,add_zero]

end Q484.Crystal
