import JMHeightClosed
namespace Q484.Height.SegreChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

theorem chartSpec_baseChange {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of (MvPolynomial {ij : I × J // ij ≠ (a,b)} K))) :
    IsClosedImmersion (pullback.snd (chartSpec K a b) f) := by
  haveI := chartSpec_closed K a b
  infer_instance

theorem chartSpec_basicOpen
    (r : MvPolynomial {ij : I × J // ij ≠ (a,b)} K) :
    IsClosedImmersion (pullback.snd (chartSpec K a b)
      (Scheme.Opens.ι (X := Spec (.of (MvPolynomial {ij : I × J // ij ≠ (a,b)} K))) (PrimeSpectrum.basicOpen r))) := by
  exact chartSpec_baseChange K a b _
end Q484.Height.SegreChart
