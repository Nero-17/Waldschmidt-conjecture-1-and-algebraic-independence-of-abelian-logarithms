import Q484.HeightComplex.PoleRootBasisKer
import Q484.HeightFull.RankStopSectionProjection
namespace Q484.Height
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 2500000
theorem rankStopSectionTorsion (N : ℕ) [NeZero N] (D : PointBiextension A L) (P : PairIndex I → A)
    (φ : H →+ A) (basePt : I → U →+ H) (liftT : ∀ j, U →+ D.H (P j))
    (proj : ∀ j x, D.π (P j) (liftT j x) = φ (basePt j.val.1 x))
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (old : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x i, basePt i (old.symm x).val = (β.symm (x.1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ j, liftT j x.val = D.j (P j) (root ((old x).2 j)).val)
    (V : D.Coordinates ι u Λ η)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (q : PairIndex I → A) (w z : PairIndex I → ℂ)
    (hq : ∀ j, N • q j = P j) (hw : ∀ j, ι (q j) = u (w j)) (hz : ∀ j, z j = N • w j) :
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ r i, basePt i (basis.symm r).val = (β.symm (r.1 i)).val) ∧
      (∀ z : killedBy N U, (basis z).1 = 0 → ∀ j, liftT j z.val = D.j (P j) (root ((basis z).2 j)).val) ∧
      ∀ (r : TorsionCoords I N) (j : PairIndex I) (v : ℤ × ℤ),
        ((v.1 : ZMod N),(v.2 : ZMod N)) = r.1 j.val.1 →
        V.value (P j) (liftT j (basis.symm r).val) (Λ v / N) (z j) =
          Complex.exp (-(η v * w j) + ((r.2 j).val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  refine hpRootBasisKer N D P φ basePt liftT proj ?_ ?_ β root V hβ hroot q w z hq hw hz
  · intro x y hx hy ha hb
    let t : killedBy N U := ⟨x-y,by change N • (x-y) = 0; rw [smul_sub,hx,hy,sub_self]⟩
    have h : (old t).1 = 0 := by
      funext i
      apply β.symm.injective
      apply Subtype.ext
      rw [← row,old.symm_apply_apply,Pi.zero_apply,map_zero]
      change basePt i (x-y) = 0
      rw [map_sub,ha,sub_self]
    have k : (old t).2 = 0 := by
      funext j
      apply root.injective
      apply Subtype.ext
      apply D.inj (P j)
      rw [← col t h,Pi.zero_apply,map_zero]
      change liftT j (x-y) = D.j (P j) 0
      rw [map_sub,hb,sub_self,map_zero]
    have ht : t = 0 := old.injective (by rw [map_zero]; exact Prod.ext h k)
    exact sub_eq_zero.mp (congrArg Subtype.val ht)
  · intro a b ha hb he
    let x := old.symm (fun i => β ⟨a i,ha i⟩,0)
    have xN : N • x.val = 0 := x.property
    have hx (i) : basePt i x.val = a i := by unfold x; rw [row,β.symm_apply_apply]
    have ex (j) : ∃ m : killedBy N (Additive Lˣ), D.j (P j) m.val = b j - liftT j x.val := by
      obtain ⟨m,hm⟩ := (D.ker (P j) (b j - liftT j x.val)).mp (by rw [map_sub,he,proj,hx,sub_self])
      refine ⟨⟨m,?_⟩,hm⟩
      change N • m = 0
      apply D.inj (P j)
      rw [map_nsmul,hm,smul_sub,hb,← map_nsmul,xN,map_zero,map_zero,sub_self]
    choose m hm using ex
    let y := old.symm (0,fun j => root.symm (m j))
    have hy : old y = (0,fun j => root.symm (m j)) := old.apply_symm_apply _
    refine ⟨x.val+y.val,by have yN : N • y.val = 0 := y.property; rw [smul_add,xN,yN,zero_add],?_,?_⟩
    · intro i
      rw [map_add,hx,← old.symm_apply_apply y,row,hy]
      change a i + (β.symm 0).val = a i
      rw [map_zero]
      exact add_zero _
    · intro j
      rw [map_add,col y (by rw [hy]) j,hy]
      change liftT j x.val + D.j (P j) (root (root.symm (m j))).val = b j
      rw [root.apply_symm_apply,hm,add_comm,sub_add_cancel]
#print axioms rankStopSectionTorsion
end Q484.Height
