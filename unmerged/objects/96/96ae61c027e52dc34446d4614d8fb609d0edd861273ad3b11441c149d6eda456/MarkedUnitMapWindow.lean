import Q484.HeightFull.MarkedUnitPairClear
namespace Q484.Height.MarkedUnit
open scoped Classical
variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

theorem image_slopeWindow (f : B →+ C) (q : B) (t : Fin 3 → B) :
    f '' (↑(slopeWindow q t) : Set B) = ↑(slopeWindow (f q) (f ∘ t)) := by
  ext x
  simp only [Set.mem_image,Finset.mem_coe,slopeWindow,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_biUnion,Finset.mem_univ,true_and,
    Function.comp_apply]
  constructor
  · rintro ⟨z,(rfl|rfl|rfl)|⟨i,h⟩,rfl⟩
    · simp
    · simp
    · simp
    · right
      refine ⟨i,?_⟩
      rcases h with rfl|rfl|rfl|rfl <;> simp
  · rintro ((rfl|rfl|rfl)|⟨i,h⟩)
    · exact ⟨0,.inl (.inl rfl),map_zero _⟩
    · exact ⟨q,.inl (.inr (.inl rfl)),rfl⟩
    · exact ⟨-q,.inl (.inr (.inr rfl)),map_neg _ _⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨t i,.inr ⟨i,.inl rfl⟩,rfl⟩
    · exact ⟨-t i,.inr ⟨i,.inr (.inl rfl)⟩,map_neg _ _⟩
    · exact ⟨q-t i,.inr ⟨i,.inr (.inr (.inl rfl))⟩,map_sub _ _ _⟩
    · exact ⟨-(q-t i),.inr ⟨i,.inr (.inr (.inr rfl))⟩,by rw [map_neg,map_sub]⟩

theorem choose_three_shifts (q A : B) (hA : addOrderOf A = 0) :
    ∃ t : Fin 3 → B, Function.Injective t ∧ (∀ i, t i ≠ 0) ∧ (∀ i, t i ≠ q) := by
  have inj : Function.Injective (fun n : ℕ => n • A) := by
    have le (m n : ℕ) (e : m • A = n • A) : m ≤ n := by
      by_contra! hn
      have hz : (m-n) • A = 0 := by
        apply add_right_cancel (b := n • A)
        rw [← add_nsmul,Nat.sub_add_cancel hn.le,zero_add,e]
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
      rw [hA,zero_dvd_iff] at hd
      omega
    exact fun m n e => le_antisymm (le m n e) (le n m e.symm)
  obtain ⟨n,hn⟩ := ((Set.finite_singleton q).preimage inj.injOn).bddAbove
  refine ⟨fun i => (n+1+i.val) • A,fun i j e => Fin.ext ?_,?_,?_⟩
  · have h := inj e
    omega
  · intro i e
    have h := inj (show (n+1+i.val) • A = 0 • A by simpa using e)
    omega
  · intro i e
    have h := hn (show n+1+i.val ∈ (fun m : ℕ => m • A) ⁻¹' ({q} : Set B) from e)
    omega

#print axioms image_slopeWindow
#print axioms choose_three_shifts
end Q484.Height.MarkedUnit
