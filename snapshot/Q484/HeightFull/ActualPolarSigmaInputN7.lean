import Q484.HeightFull.ActualBostPeriodInputs

namespace Q484.HeightFull.ActualVectorAtlas
open Q484.Height Q484.HeightGrid Q484.Crystal
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem actualPolarSigmaInputN7 (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b])
    {S : ℂ → ℂ} (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z) :
    let L : PeriodPair := ⟨a,b,hi⟩
    ∃ D : ℂ → ℂ,
      SlopeDisc S D L.weierstrassP L.derivWeierstrassP (fun z => deriv S z / S z) ⊤ ∧
      ∀ z, S z = 0 → deriv S z ≠ 0 := by
  let L : PeriodPair := ⟨a,b,hi⟩
  obtain ⟨h,period⟩ := vectorSigmaBasis a b u v hi diff one zeros first second
  have odd := vectorSigmaOdd h L norm zeros (fun z => (period z).mp)
  obtain ⟨D,d⟩ := vectorSigmaClassical h L odd zeros (fun z => (period z).mp)
  exact ⟨D,d,fun z hz => h.simple z hz⟩

#print axioms actualPolarSigmaInputN7
end Q484.HeightFull.ActualVectorAtlas
