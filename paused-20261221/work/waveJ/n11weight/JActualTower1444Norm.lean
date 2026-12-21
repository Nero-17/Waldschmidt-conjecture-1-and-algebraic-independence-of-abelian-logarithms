import Q484.Curve.PointNormCompatibility
namespace Q484.Curve
open WeierstrassCurve.Affine
variable [DecidableEq DescentField]

theorem tower1444NormSpan {F : Type*} [Field F] [CharZero F] [DecidableEq F]
    (ι : DescentField →+* F) (σ : F →+* F)
    (hinj : Function.Injective (fun i : Fin 5 => σ^[i.val] (ι descentTheta)))
    (a : ModTwo (descentCurve DescentField).Point)
    (ha : a ∈ Submodule.span (ZMod 2)
      ({QuotientAddGroup.mk ellipticFirst, QuotientAddGroup.mk ellipticSecond} :
        Set (ModTwo (descentCurve DescentField).Point))) :
    normFive (unitClassMap σ)
      (kummerFirstModTwo F (onModTwo (descentPointMap ι) a)) = 0 ∧
    normFive (unitClassMap σ)
      (kummerSecondModTwo F (onModTwo (descentPointMap ι) a)) = 0 := by
  have hall : classNorm (kummerFirstModTwo DescentField a) = 0 ∧
      classNorm (kummerSecondModTwo DescentField a) = 0 := by
    induction ha using Submodule.span_induction with
    | mem z hz =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ellipticPointNorms ellipticFirst (Or.inl rfl)
      · exact ellipticPointNorms ellipticSecond (Or.inr rfl)
    | zero => simp
    | add x y _ _ hx hy => simp [map_add, hx.1, hx.2, hy.1, hy.2]
    | smul c x _ hx => simp [map_smul, hx.1, hx.2]
  constructor
  · rw [kummerFirst_natural ι a, classNormFive ι σ hinj, hall.1, map_zero]
  · rw [kummerSecond_natural ι a, classNormFive ι σ hinj, hall.2, map_zero]

#print axioms tower1444NormSpan
end Q484.Curve
