import Q484.Height.BernardiAnalyticBuild
import Q484.Height.BernardiInverseT

namespace Q484.Height
open Filter Topology Q484.Signed

theorem rankChartLawContinuous {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [NormedField K] (u : K → G) (T : G → K) (F : K → K → K)
    (cu : Tendsto u (𝓝 0) (𝓝 0)) (ct : Tendsto T (𝓝 0) (𝓝 0))
    (tu : ∀ᶠ t in 𝓝 0, T (u t) = t)
    (law : ∀ᶠ z : G × G in 𝓝 0, T (z.1 + z.2) = F (T z.1) (T z.2)) :
    Tendsto (fun z : K × K => F z.1 z.2) (𝓝 0) (𝓝 0) := by
  have f : Tendsto (fun a : K × K => a.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have g : Tendsto (fun a : K × K => a.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have pair : Tendsto (fun a : K × K => (u a.1,u a.2)) (𝓝 0) (𝓝 0) :=
    (cu.comp f).prodMk_nhds (cu.comp g)
  have sum : Tendsto (fun a : K × K => u a.1 + u a.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using (cu.comp f).add (cu.comp g)
  apply (ct.comp sum).congr'
  filter_upwards [pair.eventually law,f.eventually tu,g.eventually tu] with z h hx hy
  change T (u z.1 + u z.2) = F (T (u z.1)) (T (u z.2)) at h
  rw [hx,hy] at h
  exact h

variable (p : ℕ) [Fact p.Prime] {W : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]}
    (D : SigmaFormalChart W P) (L : ℚ_[p] → ℚ_[p])

theorem rankAnalyticLogUnique (hL : ∀ᶠ z in 𝓝 0, L ((bernardiAnalyticBuild D).t z) = z) :
    L =ᶠ[𝓝 0] bernardiInverseT p D := by
  obtain ⟨hc,hz,hr,_⟩ := bernardiInverseT_spec p D
  have ht := hc.tendsto
  rw [hz] at ht
  filter_upwards [ht.eventually hL,hr] with t h he
  rw [bernardiAnalyticBuild_t,he] at h
  exact h

theorem rankAnalyticLogLaw (hL : ∀ᶠ z in 𝓝 0, L ((bernardiAnalyticBuild D).t z) = z)
    (F : ℚ_[p] → ℚ_[p] → ℚ_[p])
    (hF : Tendsto (fun z : ℚ_[p] × ℚ_[p] => F z.1 z.2) (𝓝 0) (𝓝 0))
    (add : ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, L (F z.1 z.2) = L z.1 + L z.2) :
    ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, bernardiInverseT p D (F z.1 z.2) =
      bernardiInverseT p D z.1 + bernardiInverseT p D z.2 := by
  have eq := rankAnalyticLogUnique p D L hL
  have f : Tendsto (fun a : ℚ_[p] × ℚ_[p] => a.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have g : Tendsto (fun a : ℚ_[p] × ℚ_[p] => a.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [add,hF.eventually eq,f.eventually eq,g.eventually eq] with z h hs hx hy
  exact hs.symm.trans (h.trans (congrArg₂ (· + ·) hx hy))

#print axioms rankChartLawContinuous
#print axioms rankAnalyticLogUnique
#print axioms rankAnalyticLogLaw
end Q484.Height
