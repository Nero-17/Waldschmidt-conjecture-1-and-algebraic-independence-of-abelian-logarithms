import Q484.HeightFull.MarkedArchSigmaExists
namespace Q484.Height
open Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData
theorem h23CubeSlope {L T A : Type} [Field L] [Algebra L ℂ]
    [AddCommGroup T] [AddCommGroup A]
    (i : Additive Lˣ →+ T) (s : A → T)
    {g₂ : L} {X Y : A → L} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y S log)
    (a b q : A) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0)
    (hab : a+b ≠ 0) (hbq : b+q ≠ 0) (haq : a+q ≠ 0) (ht : a+b+q ≠ 0) :
    (∃ m, i m = s a + s b - s (a+b) ∧
      algebraMap L ℂ (m.toMul : L) = sigmaMultiply S (log a) (log b) (log q)) ↔
    ∃ m, i m = s a + s b - s (a+b) ∧
      (m.toMul : L) = (-algebraicSlope g₂ X Y a b - algebraicSlope g₂ X Y (a+b) q)⁻¹ := by
  rw [d.genericValue a b q ha hb hq hab hbq haq ht]
  exact exists_congr fun _ => and_congr_right fun _ => (algebraMap L ℂ).injective.eq_iff
#print axioms h23CubeSlope
end Q484.Height
