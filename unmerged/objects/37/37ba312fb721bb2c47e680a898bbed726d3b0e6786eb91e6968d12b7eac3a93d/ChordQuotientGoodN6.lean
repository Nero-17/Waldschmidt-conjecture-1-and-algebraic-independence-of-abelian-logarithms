import Q484.Unnumbered.ChordQuotientN6
import Q484.Unnumbered.ChordParameterGoodN6
import Q484.Unnumbered.CubicYN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
theorem chordQuotientGoodN6 {K : Type} [Field K] [CharZero K] (A : AbelianVariety K)
    (U : A.variety.left.Opens) (he : pointSupport A.variety A.origin ∈ U)
    (a b x y : Γ(A.variety.left,U))
    (hx : sectionValue U x A.origin.left he = sectionValue U a A.origin.left he)
    (hy : sectionValue U y A.origin.left he = sectionValue U b A.origin.left he)
    (hb : sectionValue U b A.origin.left he ≠ 0)
    (V : A.variety.left.Opens) (hv : pointSupport A.variety A.origin ∈ V)
    (h : V ≤ U) (t : Γ(A.variety.left,V))
    (eq : t * A.variety.left.presheaf.map (homOfLE h).op (chordC a b x y) =
        A.variety.left.presheaf.map (homOfLE h).op (-(x-a)*chordB a b x y))
    (dim : Module.finrank K (lieSpace A.variety A.origin) = 1)
    (v : lieSpace A.variety A.origin)
    (hd : germDifferential A.variety A.origin (A.variety.left.presheaf.germ U _ he (x-a)) v ≠ 0) :
    A.goodParameters (cubicYChart A V hv t) := by
  classical
  let g := A.variety.left.presheaf.germ U _ he
  let ε := Lie.augmentation A.variety A.origin
  have val (s : Γ(A.variety.left,U)) : ε (g s) = sectionValue U s A.origin.left he :=
    stoll_augmentation_section (A := A.variety) (e := A.origin) U he s
  have heq := congrArg (A.variety.left.presheaf.germ V _ hv) eq
  rw [map_mul, A.variety.left.presheaf.germ_res_apply, A.variety.left.presheaf.germ_res_apply,
    map_mul,map_neg,neg_mul] at heq
  have dx : ε (g (x-a)) = 0 := by rw [map_sub,map_sub,val,val,hx,sub_self]
  have bn : ε (g (chordB a b x y)) ≠ 0 := by
    have H : chordB (sectionValue U a A.origin.left he) (sectionValue U b A.origin.left he)
        (sectionValue U a A.origin.left he) (sectionValue U b A.origin.left he) ≠ 0 := by
      unfold chordB
      rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_zero, ← two_mul]
      exact pow_ne_zero 2 (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hb)
    simpa only [chordB,map_sub,map_mul,map_add,map_pow,val,hx,hy] using H
  have cn : ε (g (chordC a b x y)) ≠ 0 := by
    simpa only [chordC,chordB,map_sub,map_mul,map_add,map_pow,val,hx,hy] using
      (chordC_at (sectionValue U a A.origin.left he) _ hb).2
  have hz : ε (A.variety.left.presheaf.germ V _ hv t) = 0 := by
    have e := congrArg ε heq
    erw [map_mul,map_neg,map_mul,dx,zero_mul,neg_zero] at e
    exact (mul_eq_zero.mp e).resolve_right cn
  exact chord_parameter_good A _ dim (g (x-a)) (g (chordB a b x y)) (g (chordC a b x y))
    heq dx bn ((stoll_augmentation_section (A := A.variety) (e := A.origin) V hv t).symm.trans hz) hz v hd
#print axioms chordQuotientGoodN6
end Q484.Unnumbered


