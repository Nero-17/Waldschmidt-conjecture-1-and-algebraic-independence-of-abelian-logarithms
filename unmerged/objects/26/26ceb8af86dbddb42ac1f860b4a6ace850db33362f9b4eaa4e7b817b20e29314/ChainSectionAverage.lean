import Mathlib
namespace Q484.JointCrystal
open scoped Classical
open Finset

theorem chainSectionAverage {G A B F : Type} [Group G] [Fintype G]
    [AddCommGroup A] [AddCommGroup B] [DistribMulAction G A] [DistribMulAction G B]
    [Field F] [CharZero F] (pr : B →+ A) (κ : pr.ker ≃+ F)
    (s : A →+ B) (h : ∀ x, pr (s x) = x)
    (equiv : ∀ (g : G) x, pr (g • x) = g • pr x)
    (a : A) (b : B) (ha : ∀ g : G, g • a = a) (hb : ∀ g : G, g • b = b) (hs : s a = b) :
    ∃ t : A →+ B, (∀ x, pr (t x) = x) ∧ (∀ (g : G) x, t (g • x) = g • t x) ∧ t a = b := by
  let n := Fintype.card G
  have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have cancel (x y : B) (hp : pr x = pr y) (hm : n • x = n • y) : x = y := by
    let z : pr.ker := ⟨x-y, by change pr (x-y) = 0; rw [map_sub,hp,sub_self]⟩
    have hz : n • z = 0 := Subtype.ext (show n • (x-y) = 0 by rw [smul_sub,hm,sub_self])
    have hk := congrArg κ hz
    rw [map_nsmul,map_zero,nsmul_eq_mul] at hk
    have he : z = 0 := κ.injective (((mul_eq_zero.mp hk).resolve_left hn).trans (map_zero κ).symm)
    exact sub_eq_zero.mp (congrArg Subtype.val he)
  let u := fun x : A => ∑ g : G, g • s (g⁻¹ • x)
  have hu (x : A) : pr (u x) = n • x := by simp [u,map_sum,equiv,h,n]
  let d := fun x : A => (⟨u x - n • s x, by
    change pr (u x - n • s x) = 0
    rw [map_sub,hu,map_nsmul,h,sub_self]⟩ : pr.ker)
  let v := fun x => κ.symm (κ (d x) / (n:F))
  let t := fun x => s x + (v x).val
  have ht (x) : pr (t x) = x := by
    unfold t
    rw [map_add,h,show pr (v x).val = 0 from (v x).property,add_zero]
  have hm (x) : n • t x = u x := by
    have hv : n • v x = d x := by
      apply κ.injective
      rw [map_nsmul,nsmul_eq_mul]
      unfold v
      rw [AddEquiv.apply_symm_apply,mul_div_cancel₀ _ hn]
    have hh : n • (v x).val = u x - n • s x := congrArg Subtype.val hv
    unfold t
    rw [smul_add,hh,add_comm,sub_add_cancel]
  let T : A →+ B :=
    { toFun := t
      map_zero' := cancel _ _ (by rw [ht,map_zero]) (by rw [hm]; simp [u])
      map_add' := fun x y => cancel _ _ (by rw [ht,map_add,ht,ht])
        (by rw [hm,smul_add,hm,hm]; simp [u,smul_add,map_add,sum_add_distrib]) }
  refine ⟨T,ht,fun g x => cancel (t (g • x)) (g • t x) ?_ ?_,cancel (t a) b ?_ ?_⟩
  · rw [ht,equiv,ht]
  · rw [hm,← smul_comm g,hm]
    unfold u
    rw [smul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro j
    simp [mul_smul]
  · rw [ht,← hs,h]
  · rw [hm]
    simp [u,ha,hs,hb,n]

#print axioms chainSectionAverage
end Q484.JointCrystal
