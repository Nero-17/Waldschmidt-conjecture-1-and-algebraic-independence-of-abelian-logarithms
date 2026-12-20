import Q484.CrystalFull.TransportRefinementEdge
import Q484.CrystalFull.TransportSubShift
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2400000

theorem transport_cast_edge (R C S V : Subalgebra k K) (e : S = V)
    (m : transportSubH1 R C ≃ₗ[k] transportSubH1 R V)
    (w : transportSubH1 R C) :
    transportSubEdge R S ((Eq.mpr (congrArg (fun A => transportSubH1 R C ≃ₗ[k]
      transportSubH1 R A) e) m) w) = transportSubEdge R V (m w) := by
  subst S
  rfl

theorem transport_side_edge (x y t : K) (c : k)
    (ht : t = y - algebraMap k K c) (ny : y ≠ 0) (nt : t ≠ 0)
    (R : Subalgebra k K) (er : R = Algebra.adjoin k ({x,y} : Set K)) :
    let C := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    ∀ w, transportSubEdge R (C ⊔ S) (transportShiftSide x y t c ht ny nt R er w) =
      transportSubEdge R C w := by
  intro C S w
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
  exact (transport_cast_edge R C (C ⊔ S) _ eq
    (transportSubSingle R C a b na nb co ea) w).trans
      (transport_single_edge R C a b na nb co ea w)


theorem transport_shift_edge (x y t : K) (c : k)
    (ht : t = y - algebraMap k K c) (ny : y ≠ 0) (nt : t ≠ 0) :
    let R := Algebra.adjoin k ({x,y} : Set K)
    let C := Algebra.adjoin k ({x/y,y⁻¹} : Set K)
    let S := Algebra.adjoin k ({x/t,t⁻¹} : Set K)
    ∀ w, transportSubEdge R S (transportShiftEquiv x y t c ht ny nt w) =
      transportSubEdge R C w := by
  intro R C S w
  have er : R = Algebra.adjoin k ({x,t} : Set K) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · exact Algebra.subset_adjoin (by simp)
      have e : y = t + algebraMap k K c := by rw [ht,sub_add_cancel]
      rw [Set.mem_singleton_iff.mp h,e]
      exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ c)
    · apply Algebra.adjoin_le
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl|h
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp h
      rw [ht]
      exact R.sub_mem (Algebra.subset_adjoin (by simp)) (R.algebraMap_mem c)
  have ht' : y = t - algebraMap k K (-c) := by rw [map_neg,ht]; ring
  let m := transportShiftSide x t y (-c) ht' nt ny R er
  let e : transportSubH1 R S ≃ₗ[k] transportSubH1 R (C ⊔ S) :=
    Eq.mpr (congrArg (fun A => transportSubH1 R S ≃ₗ[k] transportSubH1 R A) (sup_comm C S)) m
  have eh (v : transportSubH1 R S) :
      transportSubEdge R (C ⊔ S) (e v) = transportSubEdge R S v :=
    (transport_cast_edge R S _ _ (sup_comm C S) m v).trans
      (transport_side_edge x t y (-c) ht' nt ny R er v)
  change transportSubEdge R S (e.symm (transportShiftSide x y t c ht ny nt R rfl w)) = _
  rw [← eh,e.apply_symm_apply]
  exact transport_side_edge x y t c ht ny nt R rfl w

end Q484.Crystal
