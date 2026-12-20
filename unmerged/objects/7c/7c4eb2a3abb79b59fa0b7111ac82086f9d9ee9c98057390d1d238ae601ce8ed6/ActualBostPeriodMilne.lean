import Q484.HeightFull.ActualBostPeriodLeg
import Q484.HeightFull.ActualPolarNoPolynomial
import Q484.HeightFull.VectorArchSigma
import Q484.HeightFull.VectorArchPeriods

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

theorem actualBostPeriodMilne [DecidableEq ℂ]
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
    (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ) (a₄ a₆ : ℂ)
    (near : let L : PeriodPair := ⟨a,b,hi⟩
      ∀ z ∉ L.lattice, L.derivWeierstrassP z ≠ 0 →
        let s := -2 * L.weierstrassP z / L.derivWeierstrassP z
        let t := -2 / L.derivWeierstrassP z
        1-a₄*s*t-a₆*t^2 ≠ 0 →
          (MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q -
            MvPolynomial.aeval ![L.weierstrassP z,L.derivWeierstrassP z / 2] P) * s = 1) :
    False := by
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
  refine actualPolarNoPolynomial h d L exp (fun z => (zeros z).trans (kernel z).symm)
    kernel period m n leg x y ?_ P Q a₄ a₆ ?_
  · intro z hz
    obtain ⟨h',e⟩ := aff z (mt (zeros z).mpr hz)
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro z hz
    exact near z (mt (zeros z).mpr hz)

#print axioms actualBostPeriodMilne
end Q484.HeightFull
