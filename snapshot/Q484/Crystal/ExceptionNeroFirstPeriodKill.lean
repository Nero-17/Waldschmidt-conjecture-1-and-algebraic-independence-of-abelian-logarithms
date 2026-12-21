import Q484.Crystal.ExceptionNeroFirstPeriodDegreeFamily
import Q484.MixedSlots.ThreeShiftPeriod

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height Q484.MixedSlots WeierstrassCurve.Affine
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000

theorem firstPeriodKill {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E F : WeierstrassCurve.Affine K} (d : CurveBetti E L) (t : CurveBetti F L)
    (q : Point (E.baseChange L) →+ Point (F.baseChange L))
    (Q : Point ((E.baseChange L).baseChange ℂ) →+ Point ((F.baseChange L).baseChange ℂ))
    (compat : ∀ x, complexPointEmbedding F L (q x) = Q (complexPointEmbedding E L x))
    (c : ℂ) (natural : ∀ z, Q (d.exp z) = t.exp (c*z))
    (R : Matrix (Fin 2) (Fin 2) ℤ)
    (hR : ∀ x y : ℤ, c * d.Λ (x,y) =
      t.Λ (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (pos : 0 < Nat.card q.ker) (y) (hy : Q y = 0) :
    Nat.card q.ker • y = 0 := by
  have hc : c ≠ 0 := by
    intro h
    let n := Nat.card q.ker
    have hn : n + 1 ≠ 0 := Nat.succ_ne_zero _
    let e := d.basis (n+1) hn
    let x := e.symm (1,0)
    have k : q x.val = 0 := by
      apply complexPointEmbedding_injective F L
      obtain ⟨z,hz⟩ := d.hexp (complexPointEmbedding E L x.val)
      rw [compat,← hz,natural,h,zero_mul,map_zero,map_zero]
    have he : n • (⟨x.val,k⟩ : q.ker) = 0 := card_nsmul_eq_zero'
    have hx : n • x.val = 0 := congrArg Subtype.val he
    have hy' : (n+1) • x.val = 0 := x.property
    rw [add_smul,hx,zero_add,one_smul] at hy'
    have hz : x = 0 := Subtype.ext hy'
    have h1 : e x = (1,0) := e.apply_symm_apply _
    rw [hz,map_zero] at h1
    haveI : Fact (1 < n+1) := ⟨Nat.succ_lt_succ pos⟩
    exact zero_ne_one (congrArg Prod.fst h1)
  have hn' (x y : ℤ) (hx : R 0 0*x+R 0 1*y = 0) (hy' : R 1 0*x+R 1 1*y = 0) :
      (x,y) = (0,0) := by
    apply d.hinj
    apply mul_left_cancel₀ hc
    rw [hR,hx,hy',show ((0,0) : ℤ × ℤ) = 0 from rfl,map_zero,map_zero,mul_zero]
  have hd : R.det ≠ 0 := by
    intro zero
    rw [Matrix.det_fin_two] at zero
    have a := hn' (R 1 1) (-R 1 0) (by linear_combination zero) (by ring)
    have b := hn' (-R 0 1) (R 0 0) (by ring) (by linear_combination zero)
    have ha : R 0 0 = 0 := congrArg Prod.snd b
    have hb : R 1 0 = 0 := neg_eq_zero.mp (congrArg Prod.snd a)
    exact one_ne_zero (congrArg Prod.fst (hn' 1 0 (by simp [ha]) (by simp [hb])))
  obtain ⟨z,rfl⟩ := d.hexp y
  rw [natural] at hy
  obtain ⟨⟨a,b⟩,hab⟩ := (t.exactness _).mp hy
  have hz : R.det • d.exp z = 0 := by
    rw [← map_zsmul]
    apply (d.exactness _).mpr
    refine ⟨(R 1 1*a-R 0 1*b,R 0 0*b-R 1 0*a),?_⟩
    apply mul_left_cancel₀ hc
    rw [hR,mul_smul_comm,← hab,← map_zsmul]
    congr 1
    ext <;> simp [Matrix.det_fin_two] <;> ring
  have hn : R.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hk : R.det.natAbs • d.exp z = 0 := by
    rcases le_total 0 R.det with h|h
    · rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonneg h,hz]
    · rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_nonpos h,neg_zsmul,hz,neg_zero]
  let e := algebraicPeriodEquiv E L d.exp d.Λ d.hexp d.hinj d.exactness _ hn (d.ha _ hn)
  let u : killedBy R.det.natAbs (Point ((E.baseChange L).baseChange ℂ)) := ⟨d.exp z,hk⟩
  have he : complexPointEmbedding E L (e.symm u).val = d.exp z :=
    congrArg Subtype.val (e.apply_symm_apply u)
  have hq : q (e.symm u).val = 0 := by
    apply complexPointEmbedding_injective F L
    rw [compat,he,natural,hy,map_zero]
  let x : q.ker := ⟨(e.symm u).val,hq⟩
  have hx' : Nat.card q.ker • x = 0 := card_nsmul_eq_zero'
  have hx : Nat.card q.ker • (e.symm u).val = 0 :=
    congrArg Subtype.val hx'
  rw [← he,← map_nsmul,hx,map_zero]

#print axioms firstPeriodKill
end Q484.Crystal.NeroFirstCopy
