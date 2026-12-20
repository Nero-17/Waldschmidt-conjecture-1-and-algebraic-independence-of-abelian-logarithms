import Q484.Height.VectorTorsion

namespace Q484.Height
variable {G A V L : Type*} [AddCommGroup G] [AddCommGroup A] [AddCommGroup V] [AddCommGroup L]

theorem rankArchVectorKernel {N : ℕ} (Q : G) (π : G →+ A)
    (nt : ∀ m : ℤ, m • (N • π Q) = 0 → m = 0)
    (U : AddSubgroup G) (sub : U ≤ AddSubgroup.zmultiples Q ⊔ killedBy N G)
    (h : U →+ V) (kill : ∀ x, N • x = 0 → π x.val = 0 → h x = 0) :
    ∀ x : U, π x.val = 0 → h x = 0 := by
  intro x hx
  apply kill x _ hx
  apply Subtype.ext
  change N • x.val = 0
  obtain ⟨a,ha,t,ht,he⟩ := AddSubgroup.mem_sup.mp (sub x.property)
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  change N • t = 0 at ht
  have eq : N • x.val = m • (N • Q) := by
    rw [← he,smul_add,ht,add_zero,smul_comm]
  have hm := nt m (by rw [← map_nsmul,← map_zsmul,← eq,map_nsmul,hx,smul_zero])
  rw [eq,hm,zero_smul]

theorem rankArchVectorAxis (π : G →+ A) (h : G →+ V)
    (ker : ∀ x, π x = 0 → h x = 0)
    (b : V → L) (zero : b 0 = 0) (odd : ∀ x, π x ≠ 0 → b (-h x) = -b (h x)) :
    ∀ a c, π a = 0 ∨ π c = 0 ∨ π a + π c = 0 → b (h (a+c)) = b (h a) + b (h c) := by
  intro a c eq
  by_cases ha : π a = 0
  · rw [map_add,ker a ha,zero,zero_add,zero_add]
  by_cases hc : π c = 0
  · rw [map_add,ker c hc,zero,add_zero,add_zero]
  have hz := ker (a+c) (by rw [map_add]; exact (eq.resolve_left ha).resolve_left hc)
  have hn := eq_neg_of_add_eq_zero_left ((map_add h a c).symm.trans hz)
  rw [hz,zero,hn,odd c hc,neg_add_cancel]

#print axioms rankArchVectorKernel
#print axioms rankArchVectorAxis
end Q484.Height
