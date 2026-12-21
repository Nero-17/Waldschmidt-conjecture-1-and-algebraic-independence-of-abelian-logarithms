import Q484.HeightComplex.RankRayComplex
import Q484.HeightComplex.RankRayCoeff

namespace Q484.HeightComplex
open PowerSeries Q484.Signed
noncomputable section

private theorem rayBase {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    (u : Fin 2 → L) (p : PowerSeries F) :
    PowerSeries.map (MvPolynomial.eval₂Hom ι u)
      (PowerSeries.map (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) p) =
      PowerSeries.map ι p := by
  ext n
  simp [coeff_map]

theorem raySpecialize {F K : Type*} [Field F] [Field K] (τ : F →+* ℂ) (σ : F →+* K)
    (s v : PowerSeries F)
    (h : ∀ a b, rayLeft (PowerSeries.map τ s) (PowerSeries.map τ v) a b =
      rayRight (PowerSeries.map τ s) (PowerSeries.map τ v) a b) (z q : K) :
    rayLeft (PowerSeries.map σ s) (PowerSeries.map σ v) z q =
      rayRight (PowerSeries.map σ s) (PowerSeries.map σ v) z q := by
  let C₀ : F →+* MvPolynomial (Fin 2) F := MvPolynomial.C
  have zero := rankRayCoeff τ
    (rayLeft (PowerSeries.map C₀ s) (PowerSeries.map C₀ v) (MvPolynomial.X 0) (MvPolynomial.X 1) -
     rayRight (PowerSeries.map C₀ s) (PowerSeries.map C₀ v) (MvPolynomial.X 0) (MvPolynomial.X 1))
    (by
      intro u
      rw [rayMap,rayBase τ u s,rayBase τ u v]
      exact sub_eq_zero.mpr (h _ _))
  have result := congrArg (PowerSeries.map (MvPolynomial.eval₂Hom σ ![z,q])) zero
  rw [rayMap,rayBase σ ![z,q] s,rayBase σ ![z,q] v,map_zero] at result
  simpa using sub_eq_zero.mp result

theorem rayValue {K : Type*} [NormedField K] [CompleteSpace K]
    {s v : PowerSeries K} {z q sz sq sr vz vq vr dz dq d₀ dr : K}
    (h : rayLeft s v z q = rayRight s v z q)
    (az : SeriesValue z s sz) (aq : SeriesValue q s sq) (ar : SeriesValue (z+q) s sr)
    (bz : SeriesValue z v vz) (bq : SeriesValue q v vq) (br : SeriesValue (z+q) v vr)
    (cz : SeriesValue z (derivative s) dz) (cq : SeriesValue q (derivative s) dq)
    (e₀ : SeriesValue 0 (derivative v) d₀) (er : SeriesValue (z+q) (derivative v) dr) :
    sr*vz*vq = (dz*sq + sz*dq)*vr + sz*sq*(d₀*vr-dr) := by
  have R {a y : K} {f : PowerSeries K} (ha : SeriesValue a f y) :
      SeriesValue 1 (rescale a f) y := by
    rw [rescale_eq_subst, PowerSeries.smul_eq_C_mul]
    apply SeriesValue.subst_linear
    rwa [mul_one]
  have lhs := (((R ar).mul (R bz)).mul (R bq)).add (((R az).mul (R aq)).mul (R er))
  have rhs := ((((R cz).mul (R aq)).add ((R az).mul (R cq))).mul (R br)).add
    (((R az).mul (R aq)).mul ((R e₀).mul (R br)))
  linear_combination lhs.unique_of_eq rhs h

#print axioms raySpecialize
#print axioms rayValue
end
end Q484.HeightComplex

