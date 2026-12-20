import Q484.Unnumbered.ParameterJoinN6
import Q484.Curve.StollGeneratedOrders
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry MvPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
attribute [local instance] sectionAlgebra Lie.localAlgebra
set_option maxHeartbeats 2400000

private theorem stoll_two_ratios {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (v : Fin 3 → R) (hv : v 1 = 1) (h : Algebra.adjoin K (Set.range v) = ⊤) :
    Function.Surjective (aeval (R := K) ![-v 0,-v 2]) := by
  let f := aeval (R := K) ![-v 0,-v 2]
  have he : Algebra.adjoin K (Set.range v) ≤ f.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨-X 0,by simp [f]⟩
    · exact ⟨1,by simp [hv]⟩
    · exact ⟨-X 1,by simp [f]⟩
  rw [h] at he
  exact fun x => he (show x ∈ (⊤ : Subalgebra K R) from trivial)

theorem cubic_stoll_y_chart [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (emb : stollProjectiveEmbedding (powerBaseObject E)
      (fun x => (c.rep Ω ((extendedPoints E).symm x)).val)) :
    ∃ (U : (powerBaseObject E).variety.left.Opens)
      (_ : pointSupport (powerBaseObject E).variety (powerBaseObject E).origin ∈ U)
      (t w : Γ((powerBaseObject E).variety.left,U)),
      (∀ (x : (powerBaseObject E).points) (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ U),
        let P := c.rep Ω ((extendedPoints E).symm x)
        sectionValue U t x.toMul.left hx = -P.val 0 / P.val 1) ∧
      w = t ^ 3 - t * w ^ 2 ∧ IsAffineOpen U ∧
      Function.Surjective (aeval (R := Ω) ![t,w]) := by
  letI := stoll_variety_irreducible (powerBaseObject E)
  letI : AlgebraicGeometry.IsReduced (powerBaseObject E).variety.left := reduced_smooth_scheme (powerBaseObject E).variety.hom
  letI : AlgebraicGeometry.IsIntegral (powerBaseObject E).variety.left := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨_,_,U,_,h⟩ := emb
  obtain ⟨aff,mem,r,gen,val⟩ := h 1
  have hy : pointSupport (powerBaseObject E).variety (powerBaseObject E).origin ∈ U 1 := by
    apply (mem 0).mpr
    change (c.rep Ω ((extendedPoints E).symm 0)).val 1 ≠ 0
    let P := c.rep Ω ((extendedPoints E).symm 0)
    have hp := (ellipticTriple_iff (descentProjective Ω) P.val).mpr P.property
    have h0 : WeierstrassCurve.Projective.Point.toAffine (descentProjective Ω) P.val = 0 :=
      by change c.coordinates.t Ω ((extendedPoints E).symm 0) = 0; rw [map_zero,map_zero]
    by_cases hz : P.val 2 = 0
    · exact WeierstrassCurve.Projective.Y_ne_zero_of_Z_eq_zero hp hz
    rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hp hz] at h0
    contradiction
  refine ⟨U 1,hy,-r 0,-r 2,?_,?_,aff,stoll_two_ratios r ?_ gen⟩
  · intro x hx
    have hv := val x hx 0
    unfold sectionValue at *
    simp only [map_neg,hv,neg_div]
  · apply stoll_section_ext (powerBaseObject E).variety
    intro x hx
    let y : (powerBaseObject E).points := Additive.ofMul x
    let P := c.rep Ω ((extendedPoints E).symm y)
    have hn : P.val 1 ≠ 0 := (mem y).mp hx
    have he := (WeierstrassCurve.Projective.equation_iff _).mp P.property.2
    simp [descentProjective,descentCurve,WeierstrassCurve.toProjective] at he
    have h0 := val y hx 0
    have h2 := val y hx 2
    change sectionValue _ _ y.toMul.left hx = sectionValue _ _ y.toMul.left hx
    unfold sectionValue at *
    simp only [map_sub,map_pow,map_mul,map_neg,h0,h2]
    change -(P.val 2 / P.val 1) = (-(P.val 0 / P.val 1)) ^ 3 -
      (-(P.val 0 / P.val 1)) * (-(P.val 2 / P.val 1)) ^ 2
    field_simp
    first | linear_combination -he | linear_combination he | grind
  · apply stoll_section_ext (powerBaseObject E).variety
    intro x hx
    let y : (powerBaseObject E).points := Additive.ofMul x
    exact (val y hx 1).trans ((div_self ((mem y).mp hx)).trans (by
      unfold sectionValue
      rw [map_one,map_one]))
end
end Q484.Unnumbered



