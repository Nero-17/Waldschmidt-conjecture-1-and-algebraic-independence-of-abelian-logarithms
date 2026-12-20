import Q484.CrystalFull.TransportSubSingle
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2400000

theorem transport_shift_open (x y t : K) (c : k)
    (ht : t = y - algebraMap k K c) (ny : y ≠ 0) (nt : t ≠ 0) :
    let C := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    C ⊔ S = transportOpen C (t/y) := by
  intro C S
  let V := transportOpen C (t/y)
  have cv : C ≤ V := le_sup_left
  apply le_antisymm
  · apply sup_le cv
    apply Algebra.adjoin_le
    intro a ha
    have hi := transport_open_inv C (t/y)
    rcases Set.mem_insert_iff.mp ha with rfl|h
    · rw [show a/t = a/y * (t/y)⁻¹ by field_simp]
      exact V.mul_mem (cv (Algebra.subset_adjoin (by simp))) hi
    · obtain rfl := Set.mem_singleton_iff.mp h
      rw [show t⁻¹ = y⁻¹ * (t/y)⁻¹ by field_simp]
      exact V.mul_mem (cv (Algebra.subset_adjoin (by simp))) hi
  · apply transport_open_le le_sup_left
    apply (show S ≤ C ⊔ S from le_sup_right)
    rw [inv_div,show y/t = 1 + algebraMap k K c * t⁻¹ by
      rw [show y = t + algebraMap k K c by rw [ht,sub_add_cancel]]; field_simp]
    exact S.add_mem S.one_mem (S.mul_mem (S.algebraMap_mem c) (Algebra.subset_adjoin (by simp)))

noncomputable def transportShiftSide (x y t : K) (c : k)
    (ht : t = y - algebraMap k K c) (ny : y ≠ 0) (nt : t ≠ 0)
    (R : Subalgebra k K)
    (er : R = Algebra.adjoin k ({x,y} : Set K)) :
    let C := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    transportSubH1 R C ≃ₗ[k] transportSubH1 R (C ⊔ S) := by
  intro C S
  let a : C := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
  let b : C := 1 - algebraMap k C c * a
  have be : (b:K) = t/y := by
    change 1 - algebraMap k K c * y⁻¹ = t/y
    rw [ht]
    field_simp
  have nb : b ≠ 0 := fun h => div_ne_zero nt ny (be.symm.trans (congrArg Subtype.val h))
  have na : a ≠ 0 := fun h => inv_ne_zero ny (congrArg Subtype.val h)
  have co : IsCoprime a b := ⟨algebraMap k C c,1,by unfold b; ring⟩
  have ea : R ⊔ C = transportOpen C (a:K) := by
    rw [er]
    exact transport_intersection_right C x y y 0 (by simp) ny (Algebra.subset_adjoin (by simp))
  have eq : C ⊔ S = transportOpen C (b:K) := by
    rw [be]
    exact transport_shift_open x y t c ht ny nt
  rw [eq]
  exact transportSubSingle R C a b na nb co ea

noncomputable def transportShiftEquiv (x y t : K) (c : k)
    (ht : t = y - algebraMap k K c) (ny : y ≠ 0) (nt : t ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set K)
    let C := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    transportSubH1 R C ≃ₗ[k] transportSubH1 R S := by
  intro R C S
  have er : R = Algebra.adjoin k ({x,t} : Set K) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp h
      have e : z = t + algebraMap k K c := by rw [ht,sub_add_cancel]
      rw [e]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ c)
    · apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp h
      rw [ht]
      exact R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)
  have e : transportSubH1 R S ≃ₗ[k] transportSubH1 R (C ⊔ S) := by
    rw [sup_comm C S]
    exact transportShiftSide x t y (-c) (by rw [map_neg,ht]; ring) nt ny R er
  exact (transportShiftSide x y t c ht ny nt R rfl).trans e.symm

end Q484.Crystal
