import Q484.Crystal.TraceTransportRelatedMap
import Q484.Crystal.TraceTransportGauge
namespace Q484.Crystal
set_option maxHeartbeats 4000000

theorem actualScalarFrob {p : ℕ} [Fact p.Prime]
    {R S K : Type} [CommRing R] [CommRing S] [Field K]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] S]
    [IsAdicComplete (Ideal.span {(p:R)}) R] [IsAdicComplete (Ideal.span {(p:S)}) S]
    (hu : ¬ IsUnit (p:R)) (hv : ¬ IsUnit (p:S))
    (f : R →+* S) (g : R →+* ℚ_[p]) (ι : ℚ_[p] →+* K) (j : S →+* K)
    (square : j.comp f = ι.comp g)
    {A : WeierstrassCurve.Affine R} [A.IsElliptic] (a : TraceFrobRelated p 1 A A) :
    let u := -((g A.a₁)^2 + 4 * g A.a₂) / 12
    let v := -((j (f A.a₁))^2 + 4 * j (f A.a₂)) / 12
    let F₀ := traceGauge u * (a.matrix hu).map g * traceGauge (-u)
    traceGauge v * ((a.map f).matrix hv).map j * traceGauge (-v) = F₀.map ι := by
  intro u v F₀
  have sc (x : R) : j (f x) = ι (g x) := DFunLike.congr_fun square x
  have four : ι (4 : ℚ_[p]) = (4 : K) := by
    simpa only [Nat.cast_ofNat] using (map_natCast ι 4)
  have twelve : ι (12 : ℚ_[p]) = (12 : K) := by
    simpa only [Nat.cast_ofNat] using (map_natCast ι 12)
  have shift : v = ι u := by
    simp only [v, u, sc, map_div₀, map_neg, map_add, map_pow, map_mul, four, twelve]
  have mapped : ((a.map f).matrix hv).map j = ((a.matrix hu).map g).map ι := by
    rw [← a.matrix_map hu f hv]
    ext i k
    exact sc _
  have gauge (x : ℚ_[p]) : (traceGauge x).map ι = traceGauge (ι x) := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [traceGauge]
  unfold F₀
  rw [Matrix.map_mul, Matrix.map_mul, gauge, gauge, map_neg, shift, mapped]
end Q484.Crystal
