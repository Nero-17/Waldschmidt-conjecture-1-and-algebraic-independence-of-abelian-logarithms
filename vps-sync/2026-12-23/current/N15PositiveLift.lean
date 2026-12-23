import Mathlib

namespace Q484.Mixed

theorem n15PositiveLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) (Φ : E →L[ℝ] ℝ)
    (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    ∃ g : ℕ, 0 < g ∧ ∃ v ∈ L, Φ v = (g : ℝ) ∧
      ∀ x ∈ L, ∃ y ∈ L, Φ y = 0 ∧ ∃ k : ℤ, x = y + k • v := by
  let H : AddSubgroup ℤ := {
    carrier := {n | ∃ x ∈ L, Φ x = (n : ℝ)}
    zero_mem' := ⟨0,L.zero_mem,by simp⟩
    add_mem' := by
      rintro a b ⟨x,hx,h⟩ ⟨y,hy,k⟩
      exact ⟨x+y,L.add_mem hx hy,by rw [map_add,h,k,Int.cast_add]⟩
    neg_mem' := by
      rintro a ⟨x,hx,h⟩
      exact ⟨-x,L.neg_mem hx,by rw [map_neg,h,Int.cast_neg]⟩ }
  obtain ⟨a,ha⟩ := H.isAddCyclic_iff_exists_zmultiples_eq.mp H.isAddCyclic
  have gen : AddSubgroup.zmultiples (a.natAbs : ℤ) = H := by
    rw [Int.zmultiples_natAbs]
    first | exact ha | exact ha.symm
  have div (x : E) (hx : x ∈ L) : ∃ k : ℤ, Φ x = (k : ℝ) * (a.natAbs : ℝ) := by
    obtain ⟨n,hn⟩ := integral x hx
    have hm : n ∈ H := ⟨x,hx,hn⟩
    rw [← gen,Int.mem_zmultiples_iff] at hm
    obtain ⟨k,hk⟩ := hm
    refine ⟨k,?_⟩
    rw [hn,hk,Int.cast_mul,Int.cast_natCast,mul_comm]
  have pos : 0 < a.natAbs := by
    obtain ⟨x,hx,hne⟩ := nonzero
    obtain ⟨k,hk⟩ := div x hx
    by_contra! h
    exact hne (by simpa [Nat.eq_zero_of_le_zero h] using hk)
  have hm : (a.natAbs : ℤ) ∈ H := by
    rw [← gen,Int.mem_zmultiples_iff] <;> exact dvd_refl _
  obtain ⟨v,hv,hφ⟩ := hm
  rw [Int.cast_natCast] at hφ
  refine ⟨a.natAbs,pos,v,hv,hφ,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := div x hx
  refine ⟨x - k • v,L.sub_mem hx (L.smul_mem k hv),?_,k,(sub_add_cancel _ _).symm⟩
  rw [map_sub,map_zsmul,hφ,zsmul_eq_mul,hk,sub_self]

end Q484.Mixed
