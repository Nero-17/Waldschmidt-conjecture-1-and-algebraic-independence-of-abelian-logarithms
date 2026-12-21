import Q484.HeightFull.RankAnalyticChange
import Q484.HeightFull.RankAnalyticExp
import Q484.HeightFull.RankAnalyticLogLaw

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
local instance localLawPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankLocalLaw (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    (origin : BernardiOrigin W p.val)
    (u : ℚ_[p.val] → bernardiFibre W p) (w L : ℚ_[p.val] → ℚ_[p.val]) :
    let x := bernardiActualX W p.val
    let y := bernardiActualY W p.val
    let t := fun A => -(x A / y A)
    let T := fun A => bernardiProjectiveT W p.val (x A) (y A)
    Tendsto u (𝓝 0) (𝓝 0) →
    (∀ᶠ A in 𝓝 0, u (t A) = A) → (∀ᶠ z in 𝓝 0, t (u z) = z) →
    (∀ᶠ z in 𝓝 0, w z = -(y (u z))⁻¹) → AnalyticAt ℚ_[p.val] w 0 → w 0 = 0 →
    (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      L (T (z.1 + z.2)) = L (T z.1) + L (T z.2)) →
    ∃ (v : ℚ_[p.val] → bernardiFibre W p) (law : ℚ_[p.val] → ℚ_[p.val] → ℚ_[p.val]),
      (Tendsto v (𝓝 0) (𝓝 0) ∧
      (∀ᶠ z in 𝓝 0, T (v z) = z) ∧ (∀ᶠ A in 𝓝 0, v (T A) = A) ∧
      (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
        T (z.1+z.2) = law (T z.1) (T z.2))) ∧
      ∀ {S : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) S),
      let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
      let l := bernardiInverseT p.val D
      (∀ᶠ z in 𝓝 0, L ((bernardiAnalyticBuild D).t z) = z) →
        ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, l (law z.1 z.2) = l z.1 + l z.2 := by
  intro x y t T hu ut tu wy hw hw0 add
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by simpa using origin.2.1.neg
  obtain ⟨v,cT,cv,vt,tv⟩ := rankAnalyticChange W p.val x y t u w ht hu ut tu
    (Eventually.of_forall fun _ => rfl) wy hw hw0
  let law := fun a b => T (v a + v b)
  have lawEq : ∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      T (z.1+z.2) = law (T z.1) (T z.2) := by
    filter_upwards [(continuous_fst.tendsto (0 : bernardiFibre W p × bernardiFibre W p)).eventually vt,
      (continuous_snd.tendsto (0 : bernardiFibre W p × bernardiFibre W p)).eventually vt] with z h₁ h₂
    exact congrArg T (congrArg₂ (· + ·) h₁.symm h₂.symm)
  refine ⟨v,law,⟨cv,tv,vt,lawEq⟩,?_⟩
  intro S d D l inverse
  apply rankAnalyticLogLaw p.val D L inverse law (rankChartLawContinuous v T law cv cT tv lawEq)
  have f : Tendsto (fun a : ℚ_[p.val] × ℚ_[p.val] => a.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have g : Tendsto (fun a : ℚ_[p.val] × ℚ_[p.val] => a.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have pair : Tendsto (fun a : ℚ_[p.val] × ℚ_[p.val] => (v a.1,v a.2)) (𝓝 0) (𝓝 0) :=
    (cv.comp f).prodMk_nhds (cv.comp g)
  filter_upwards [pair.eventually add,f.eventually tv,g.eventually tv] with z h h₁ h₂
  exact h.trans (congrArg₂ (· + ·) (congrArg L h₁) (congrArg L h₂))

#print axioms rankLocalLaw
end Q484.Height
