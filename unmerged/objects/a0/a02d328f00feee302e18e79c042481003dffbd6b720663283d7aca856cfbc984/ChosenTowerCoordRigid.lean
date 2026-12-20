import Q484.HeightFull.TorsionBUnique
import Q484.SignedFull.DirectPsiManyCoordLong
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.Signed.Direct
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem chosenTowerCoordRigid {F G k : Type} [Field F] [CharZero F] [DecidableEq F]
    [Field k] [DecidableEq k] [AddCommGroup G] {N : ℕ} [NeZero N]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F)
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (π : G ≃+ killedBy N D.toAffine.Point)
    (coord : G → Fin 3 → F)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (hz : coord 0 = 0)
    (hxy : ∀ P, P ≠ 0 →
      let T := (π P).val
      let x := affineCoords E.toAffine (jetLabelPoint e T) false
      let y := affineCoords E.toAffine (jetLabelPoint e T) true
      coord P 1 = x + E.b₂/12 ∧ coord P 2 = 2*y+E.a₁*x+E.a₃)
    (hs : ∀ P Q, P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 → coord P 1 ≠ coord Q 1 →
      coord P 0 + coord Q 0 - coord (P+Q) 0 =
        (coord P 2 - coord Q 2) / (2 * (coord P 1 - coord Q 1))) :
    ∀ P, coord P = psiManyCoord D E e b (π P).val := by
  let lift := fun T : D.toAffine.Point => if h : N • T = 0 then π.symm ⟨T,h⟩ else 0
  have proj (T : D.toAffine.Point) (h : N • T = 0) : (π (lift T)).val = T := by
    simp only [lift,dif_pos h,π.apply_symm_apply]
  have nz (T : D.toAffine.Point) (h : N • T = 0) (n : T ≠ 0) : lift T ≠ 0 := by
    intro eq
    apply n
    rw [← proj T h,eq,map_zero]
    rfl
  have h₀ := torsion_b_unique (fun T => coord (lift T) 0) b N (NeZero.pos N) card
  have same : ∀ T, N • T = 0 → T ≠ 0 → coord (lift T) 0 = b T := by
    apply h₀
    intro P Q hp hq np nq ne nn
    have hpq : N • (P+Q) = 0 := by rw [nsmul_add,hp,hq,add_zero]
    have hplus : lift (P+Q) = lift P + lift Q := by
      apply π.injective
      rw [map_add]
      exact Subtype.ext (by rw [AddSubgroup.coe_add,proj _ hpq,proj _ hp,proj _ hq])
    have hp' := hxy (lift P) (nz P hp np)
    have hq' := hxy (lift Q) (nz Q hq nq)
    dsimp only at hp' hq'
    rw [proj P hp] at hp'
    rw [proj Q hq] at hq'
    have sep := (trace_slope_coordinate D.toAffine Q P nq np ne nn).symm
    have dif := jetModelSlope_sep D E e P Q hp hq np nq sep
    have diff : coord (lift P) 1 ≠ coord (lift Q) 1 := by
      rw [hp'.1,hq'.1]
      exact fun h => dif (add_right_cancel h)
    have hn : lift P + lift Q ≠ 0 := hplus ▸ nz (P+Q) hpq (fun h => nn (eq_neg_of_add_eq_zero_left h))
    obtain ⟨u,v,l,m,t,h₁,h₂,h₃,h₄⟩ := law P Q hp hq np nq sep
    rw [hplus,hs _ _ (nz P hp np) (nz Q hq nq) hn diff,hp'.2,hq'.2,hp'.1,hq'.1]
    exact h₄.symm.trans (by linear_combination -h₁ - h₂ + h₃)
  intro P
  by_cases hp : P = 0
  · subst P
    simp [hz,psiManyCoord]
  have nt : (π P).val ≠ 0 := fun h => hp (π.injective ((Subtype.ext h : π P = 0).trans (map_zero π).symm))
  have h := same (π P).val (π P).property nt
  have eq : lift (π P).val = P := by simp only [lift,dif_pos (show N • (π P).val = 0 from (π P).property),π.symm_apply_apply]
  rw [eq] at h
  simp only [psiManyCoord,if_neg nt]
  funext j
  fin_cases j
  · exact h
  · exact (hxy P hp).1
  · exact (hxy P hp).2
#print axioms chosenTowerCoordRigid
end Q484.HeightFull
