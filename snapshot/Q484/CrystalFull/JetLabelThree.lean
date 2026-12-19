import Q484.CrystalFull.JetLabelFlex
import Q484.CrystalFull.JetLabelOdd

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve WeierstrassCurve.Affine

set_option maxHeartbeats 2000000

theorem jetLabelThree {A F : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [DecidableEq (ResidueField A)] [Field F] [DecidableEq F]
    (W : WeierstrassCurve A) (ι : A →+* F)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField A))
    (source : E = W.map ι) (special : D = W.map (residue A))
    (r : E.toAffine.Point → D.toAffine.Point)
    (hr : TracePointResidue ι (residue A) E D r)
    {N : ℕ} (dvd : 3 ∣ N) (unit : IsUnit (3 : A))
    (card : Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} = 3^2) :
    JetLabelFiniteAux E D r N := by
  have ex : ∃ Q : D.toAffine.Point, (3:ℕ) • Q = 0 ∧ Q ≠ 0 := by
    by_contra! bad
    letI : Subsingleton {P : D.toAffine.Point // (3:ℕ) • P = 0} :=
      ⟨fun P Q => Subtype.ext ((bad P.val P.property).trans (bad Q.val Q.property).symm)⟩
    have le : Nat.card {P : D.toAffine.Point // (3:ℕ) • P = 0} ≤ 1 :=
      by
        simpa using Nat.card_le_card_of_injective
          (fun _ : {P : D.toAffine.Point // (3:ℕ) • P = 0} => ())
          (fun _ _ _ => Subsingleton.elim _ _)
    rw [card] at le
    norm_num at le
  subst E D
  obtain ⟨Q,hq,hn⟩ := ex
  cases Q with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have ne : y ≠ (W.map (residue A)).toAffine.negY x y := by
      intro eq
      have neg : (Point.some x y h : (W.map (residue A)).toAffine.Point) = -Point.some x y h := by
        rw [Point.neg_some,Point.some.injEq]
        exact ⟨rfl,eq⟩
      rw [show (3:ℕ)=2+1 from rfl,add_smul,one_smul,two_nsmul,
        eq_neg_iff_add_eq_zero.mp neg,zero_add] at hq
      exact hn hq
    have good : 2*y + residue A W.a₁*x + residue A W.a₃ ≠ 0 := by
      intro eq
      apply ne
      rw [negY]
      simp only [WeierstrassCurve.map,toAffine]
      linear_combination eq
    obtain ⟨a,ha,ra⟩ := jetLabelFlexRoot W unit x ((jetLabelThreeIff _ x y h ne).mp hq)
      ((jetLabelCubic_eq _ x y h.1).trans_ne (pow_ne_zero 2 good))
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
    have ht : (3:ℕ) • (Point.some _ _ ns : (W.map ι).toAffine.Point) = 0 := by
      apply (jetLabelThreeIff _ _ _ ns n).mpr
      simpa only [jetLabelFlex,b₂,b₄,b₆,b₈,WeierstrassCurve.map,toAffine,
        map_mul,map_add,map_sub,map_ofNat,map_pow,map_zero] using congrArg ι ha
    obtain ⟨_,e⟩ := hr.integral a b ns
    refine ⟨_,jetLabelMultiple dvd ht,?_⟩
    rw [e]
    refine ⟨(fun he => by cases he),?_⟩
    change 2*residue A b + residue A W.a₁*residue A a + residue A W.a₃ ≠ 0
    rw [ra,rb]
    exact good

end Q484.CrystalFull
