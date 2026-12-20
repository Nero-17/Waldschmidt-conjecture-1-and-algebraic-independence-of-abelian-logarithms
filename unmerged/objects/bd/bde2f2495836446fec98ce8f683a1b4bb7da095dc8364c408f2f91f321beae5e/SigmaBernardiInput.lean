import Q484.Signed.SigmaBernardiMorphismLog
import Q484.Height.BernardiLocalPair

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.Mixed Filter Topology PowerSeries
open scoped Classical
noncomputable section

local instance bernardiDataPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)]

set_option maxHeartbeats 5000000 in
structure SigmaBernardiData (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) (E' : WeierstrassCurve K)
    [∀ q, TopologicalSpace (bernardiFibre W q)] where
  fg : AddGroup.FG (W.map (Int.castRingHom ℚ)).Point
  hW : W.Δ ≠ 0
  top : ∀ q, IsTopologicalAddGroup (bernardiFibre W q)
  compact : ∀ q, CompactSpace (bernardiFibre W q)
  sep : ∀ q, T2Space (bernardiFibre W q)
  disconnected : ∀ q, TotallyDisconnectedSpace (bernardiFibre W q)
  lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A
  e : ℚ_[p.val] → bernardiFibre W p
  he : Filter.map e (𝓝 0) = 𝓝 0
  haddExp : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2
  a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val]))
  ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z))
  complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ))
  g₀ : PowerSeries ℂ
  cg : constantCoeff g₀ = 1
  dg : constantCoeff (derivative g₀) = 0
  f₀ : ℂ → ℂ
  df : ℂ → ℂ
  hf : ∀ z, SeriesValue z (X*g₀) (f₀ z)
  hd : ∀ z, SeriesValue z (derivative (X*g₀)) (df z)
  curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ e : ℂ,
      SeriesValue z (derivative (derivative (X*g₀))) e ∧
      complexChart.w z*(e*f₀ z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f₀ z)^2
  fw : ∀ z v q, BernardiEntireIdentity f₀ df z v q
  φ : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point →+ E'.toAffine.Point
  kernel : Fintype φ.ker
  x : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField
  y : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField
  ev :
    letI := bernardi_curve_elliptic W hW K
    let A := Classical.choice (trace_atlas ((bernardiCurve W).map (algebraMap ℚ K)).toAffine)
    ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (φ P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (φ P) true
  definedOver :
    letI := Algebra.compHom ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField
      (algebraMap F K)
    let H := IntermediateField.adjoin F
      ({traceGenericX ((bernardiCurve W).map (algebraMap ℚ K)).toAffine,
        traceGenericY ((bernardiCurve W).map (algebraMap ℚ K)).toAffine} :
        Set ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.FunctionField)
    x ∈ H ∧ y ∈ H

end
end Q484.Signed
