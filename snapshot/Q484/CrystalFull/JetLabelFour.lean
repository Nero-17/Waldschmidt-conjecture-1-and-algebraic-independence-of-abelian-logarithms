import Q484.CrystalFull.JetLabelHalfRoot
import Q484.CrystalFull.JetLabelOdd

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

set_option maxHeartbeats 2000000

theorem jetLabelFour {A F : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [DecidableEq (ResidueField A)] [Field F] [DecidableEq F]
    (W : WeierstrassCurve A) (ι : A →+* F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField A))
    (source : E = W.map ι) (special : D = W.map (residue A))
    (r : E.toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) E D r)
    {N : ℕ} (dvd : 4 ∣ N) (unit : IsUnit (4 : A))
    (card : Nat.card {P : D.toAffine.Point // (4:ℕ) • P = 0} = 4^2)
    (card₂ : Nat.card {P : D.toAffine.Point // (2:ℕ) • P = 0} = 2^2) :
    JetLabelFiniteAux E D r N := by
  have ex : ∃ Q : D.toAffine.Point, (4:ℕ) • Q = 0 ∧ (2:ℕ) • Q ≠ 0 := by
    by_contra! bad
    letI : Finite {P : D.toAffine.Point // (2:ℕ) • P = 0} :=
      Nat.finite_of_card_ne_zero (card₂.trans_ne (by decide))
    let f : {P : D.toAffine.Point // (4:ℕ) • P = 0} →
        {P : D.toAffine.Point // (2:ℕ) • P = 0} := fun P => ⟨P.val,bad P.val P.property⟩
    have inj : Function.Injective f := by
      intro P Q e
      have ee := congrArg Subtype.val e
      exact Subtype.ext ee
    have le := Nat.card_le_card_of_injective f inj
    rw [card,card₂] at le
    norm_num at le
  subst E D
  obtain ⟨Q,hq,hn⟩ := ex
  have nz : Q ≠ 0 := fun e => hn (by rw [e,two_nsmul,zero_add])
  cases Q with
  | zero => exact (nz rfl).elim
  | some x y h =>
    let C := (W.map (residue A)).toAffine
    have ne : y ≠ C.negY x y := by
      intro eq
      apply hn
      rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq]
      exact ⟨rfl,eq⟩
    have good : 2*y + residue A W.a₁*x + residue A W.a₃ ≠ 0 := by
      intro eq
      apply ne
      rw [negY]
      simp only [C,WeierstrassCurve.map,toAffine]
      linear_combination eq
    let t := C.addX x x (C.slope x x y y)
    have ht : jetLabelCubic C t = 0 := (jetLabelFourIff C x y h ne).mp hq
    have nx : x ≠ t := fun e => hn ((jetLabelTwo C x y h).mpr (by rw [e]; exact ht))
    have u₀ : (4:ResidueField A) ≠ 0 := by simpa only [map_ofNat] using (unit.map (residue A)).ne_zero
    have hl := (jetLabelHalf C x t u₀ ht).mp (jetLabelDouble C x y h.1 ne)
    have nd := hl.symm.trans_ne (mul_ne_zero u₀ (pow_ne_zero 2 (sub_ne_zero.mpr nx)))
    obtain ⟨z,hz,rz⟩ := jetLabelTwoRoot W unit t ht nd
    obtain ⟨a,ha,ra⟩ := jetLabelHalfRoot W unit z x (by rw [rz]; exact hl) (by rw [rz]; exact nx)
    obtain ⟨b,hb,rb⟩ := jetLabelHenselY W a y (by rw [ra]; exact h.1) (by rw [ra]; exact good)
    have ns : (W.map ι).toAffine.Nonsingular (ι a) (ι b) :=
      equation_iff_nonsingular.mp (hb.map ι)
    have u : IsUnit (2*b+W.a₁*a+W.a₃) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      simpa only [map_add,map_mul,map_ofNat,ra,rb] using good
    have n : ι b ≠ (W.map ι).toAffine.negY (ι a) (ι b) := by
      intro eq
      apply (u.map ι).ne_zero
      rw [negY] at eq
      simp only [WeierstrassCurve.map,toAffine,map_add,map_mul,map_ofNat] at eq ⊢
      linear_combination eq
    let B := (W.map ι).toAffine
    have ht' : (4:ℕ) • (Point.some _ _ ns : B.Point) = 0 := by
      apply (jetLabelFourIff B _ _ ns n).mpr
      have h₂ : jetLabelCubic B (ι z) = 0 := by
        simpa only [B,jetLabelCubic,b₂,b₄,b₆,WeierstrassCurve.map,toAffine,
          map_mul,map_add,map_sub,map_ofNat,map_pow,map_zero] using congrArg ι hz
      have u₁ : (4:F) ≠ 0 := by simpa only [map_ofNat] using (unit.map ι).ne_zero
      have hh := (jetLabelHalf B (ι a) (ι z) u₁ h₂).mpr (by
        simpa only [B,jetLabelCubicD,b₂,b₄,WeierstrassCurve.map,toAffine,
          map_mul,map_add,map_sub,map_ofNat,map_pow,map_zero] using congrArg ι ha)
      have ng : jetLabelCubic B (ι a) ≠ 0 := by
        rw [jetLabelCubic_eq B _ _ ns.1]
        apply pow_ne_zero
        simpa only [B,WeierstrassCurve.map,toAffine,map_add,map_mul,map_ofNat] using (u.map ι).ne_zero
      have e := mul_right_cancel₀ ng ((jetLabelDouble B _ _ ns.1 n).trans hh.symm)
      rw [sub_right_inj.mp e]
      exact h₂
    obtain ⟨_,e⟩ := hr.integral a b ns
    refine ⟨_,jetLabelMultiple dvd ht',?_⟩
    rw [e]
    refine ⟨(fun he => by cases he),?_⟩
    change 2*residue A b + residue A W.a₁*residue A a + residue A W.a₃ ≠ 0
    rw [ra,rb]
    exact good

end Q484.CrystalFull


