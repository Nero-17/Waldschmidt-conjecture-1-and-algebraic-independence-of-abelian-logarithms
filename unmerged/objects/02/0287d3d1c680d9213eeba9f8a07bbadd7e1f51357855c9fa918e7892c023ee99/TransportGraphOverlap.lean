import Q484.CrystalFull.TransportOpenLocalization

namespace Q484.Crystal
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 1900000

theorem transport_open_le {R S : Subalgebra k K} {d : K} (h : R ≤ S) (hd : d⁻¹ ∈ S) :
    transportOpen R d ≤ S := by
  apply sup_le h
  apply Algebra.adjoin_le
  simpa using hd

theorem transport_open_inv (R : Subalgebra k K) (d : K) : d⁻¹ ∈ transportOpen R d :=
  (show Algebra.adjoin k ({d⁻¹} : Set K) ≤ transportOpen R d from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem transport_graph_overlap (R : Subalgebra k K) (x t e : K) (n : ℕ)
    (hx : x ∈ R) (ht : t ∈ R) (he : e ∈ R) (nt : t ≠ 0) (ne : e ≠ 0) :
    R ⊔ transportOpen (Algebra.adjoin k ({x/t,t⁻¹} : Set K)) (e^3/t^n) =
      transportOpen R (t*e) := by
  let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
  let V := transportOpen S (e^3/t^n)
  let T := R ⊔ V
  let W := transportOpen R (t*e)
  have rw' : R ≤ W := le_sup_left
  have sv : S ≤ V := le_sup_left
  have vt : V ≤ T := le_sup_right
  have rt : R ≤ T := le_sup_left
  apply le_antisymm
  · apply sup_le rw'
    have ti : t⁻¹ ∈ W := transport_open_mem (mul_ne_zero nt ne)
      (by rw [mul_comm t e,mul_assoc,mul_inv_cancel₀ nt,mul_one]; exact he)
    have ei : e⁻¹ ∈ W := transport_open_mem (mul_ne_zero nt ne)
      (by rw [mul_assoc,mul_inv_cancel₀ ne,mul_one]; exact ht)
    apply transport_open_le
    · apply Algebra.adjoin_le
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl|h
      · rw [div_eq_mul_inv]
        exact W.mul_mem (rw' hx) ti
      obtain rfl := Set.mem_singleton_iff.mp h
      exact ti
    · rw [inv_div,div_eq_mul_inv,← inv_pow]
      exact W.mul_mem (W.pow_mem (rw' ht) _) (W.pow_mem ei _)
  · apply transport_open_le rt
    have ti : t⁻¹ ∈ T := vt (sv (Algebra.subset_adjoin (by simp)))
    have bi : (e^3/t^n)⁻¹ ∈ T := vt (transport_open_inv S _)
    have ei : e⁻¹ ∈ T := by
      have eq : e⁻¹ = (e^3/t^n)⁻¹ * (t⁻¹)^n * e^2 := by
        rw [inv_div,inv_pow]
        field_simp
      rw [eq]
      exact T.mul_mem (T.mul_mem bi (T.pow_mem ti _)) (T.pow_mem (rt he) _)
    rw [mul_inv_rev]
    exact T.mul_mem ei ti

end Q484.Crystal
