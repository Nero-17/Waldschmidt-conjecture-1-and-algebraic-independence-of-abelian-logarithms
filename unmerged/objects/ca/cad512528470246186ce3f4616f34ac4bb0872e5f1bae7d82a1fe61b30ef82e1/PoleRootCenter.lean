import Q484.HeightFull.GridNaturalCenter
import Q484.HeightFull.GridRootSection
import Q484.HeightFull.GridRootAdjust
namespace Q484.Height.PointBiextension
open Q484.Crystal Q484.Mixed
variable {A C L U H I : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    [AddCommGroup U] [AddCommGroup H] [LinearOrder I] {N : ℕ} [NeZero N]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 1600000

theorem hpRootExp (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (m : ZMod N) : algebraMap L ℂ ((root m).val.toMul : L) =
      Complex.exp ((m.val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  have hm : root m = m.val • root 1 := by rw [← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [hm]
  change algebraMap L ℂ (((root 1).val.toMul ^ m.val : Lˣ) : L) = _
  rw [Units.val_pow_eq_pow_val,map_pow,hroot,Complex.exp_nat_mul]

theorem hpRootCenter (V : D.Coordinates ι u Λ η)
    (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (φ : H →+ A)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (j : PairIndex I) (b : A) (w q : ℂ) (hw : q = N • w) (lift : U →+ D.H b)
    (spl : (killedBy N A × killedBy N (Additive Lˣ)) ≃+ killedBy N (D.H b))
    (hv : ∀ a m v, ι a.val = u (Λ v / N) →
        V.value b (spl (a,m)).val (Λ v / N) (N • w) =
          Complex.exp (-(η v * w)) * algebraMap L ℂ (m.val.toMul : L))
    (matchRow : ∀ r : TorsionCoords I N, lift (basis.symm r).val =
      (spl (torsionProjection N φ (β.symm (r.1 j.val.1)), root (r.2 j))).val)
    (r : TorsionCoords I N) (v : ℤ × ℤ)
    (hr : ((v.1 : ZMod N),(v.2 : ZMod N)) = r.1 j.val.1) :
    V.value b (lift (basis.symm r).val) (Λ v / N) q =
      Complex.exp (-(η v * w) + ((r.2 j).val : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  have he := hβ v
  rw [hr] at he
  rw [matchRow,hw,hv _ _ v he,hpRootExp root hroot,Complex.exp_add]
#print axioms hpRootCenter
end Q484.Height.PointBiextension
