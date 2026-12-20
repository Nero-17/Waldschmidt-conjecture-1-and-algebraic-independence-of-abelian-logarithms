import Q484.HeightFull.ActualBostPeriodLeg
import Q484.HeightFull.ActualPolarNoPolynomial
import Q484.HeightFull.VectorArchSigma
import Q484.HeightFull.VectorArchPeriods

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem actualBostPeriodInputs [DecidableEq ℂ]
    (W : WeierstrassCurve.Affine ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.Point) (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b])
    {S : ℂ → ℂ} (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (aff : ∀ z ∉ (⟨a,b,hi⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨a,b,hi⟩ : PeriodPair).weierstrassP z)
        ((⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2) h)
    : let L : PeriodPair := ⟨a,b,hi⟩
      ∃ (D : ℂ → ℂ) (m n : ℤ × ℤ) (x y : W.Point → ℂ),
        SigmaPeriods S (vectorLatticeMap a b) (vectorLatticeMap u v) ∧
        SlopeDisc S D L.weierstrassP L.derivWeierstrassP (fun z => deriv S z / S z) ⊤ ∧
        (∀ z, S z = 0 ↔ exp z = 0) ∧
        (∀ z, z ∈ L.lattice ↔ ∃ k, vectorLatticeMap a b k = z) ∧
        vectorLatticeMap a b m * vectorLatticeMap u v n ≠
          vectorLatticeMap a b n * vectorLatticeMap u v m ∧
        ∀ z, S z ≠ 0 → x (exp z) = L.weierstrassP z ∧ y (exp z) = L.derivWeierstrassP z / 2 := by
  let L : PeriodPair := ⟨a,b,hi⟩
  obtain ⟨h,period⟩ := vectorSigmaBasis a b u v hi diff one zeros first second
  have odd := vectorSigmaOdd h L norm zeros (fun z => (period z).mp)
  obtain ⟨D,d⟩ := vectorSigmaClassical h L odd zeros (fun z => (period z).mp)
  obtain ⟨m,n,leg⟩ := actualBostPeriodLeg h L zeros period (vectorLatticeMap_injective a b hi)
  let x : W.Point → ℂ := fun p => match p with
    | .zero => 0
    | .some r _ _ => r
  let y : W.Point → ℂ := fun p => match p with
    | .zero => 0
    | .some _ r _ => r
  refine ⟨D,m,n,x,y,h,d,fun z => (zeros z).trans (kernel z).symm,period,leg,?_⟩
  intro z hz
  obtain ⟨h',e⟩ := aff z (mt (zeros z).mpr hz)
  rw [e]
  exact ⟨rfl,rfl⟩

#print axioms actualBostPeriodInputs
end Q484.HeightFull
