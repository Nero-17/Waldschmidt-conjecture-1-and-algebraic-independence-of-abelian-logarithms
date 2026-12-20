import Q484.Height.BernardiActualExp

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical

private theorem rankExpFromInverse {G K : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [NormedField K]
    (e : K → G) (l : G → K)
    (ce : Tendsto e (𝓝 0) (𝓝 0)) (cl : Tendsto l (𝓝 0) (𝓝 0))
    (le' : ∀ᶠ x in 𝓝 0, l (e x) = x) (el : ∀ᶠ A in 𝓝 0, e (l A) = A)
    (add : ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2) :
    Filter.map e (𝓝 0) = 𝓝 0 ∧
      ∀ᶠ z : K × K in 𝓝 0, e (z.1 + z.2) = e z.1 + e z.2 := by
  constructor
  · refine le_antisymm ce ?_
    intro s hs
    filter_upwards [cl.eventually (show ∀ᶠ x in 𝓝 0, e x ∈ s from hs),el] with A ha h
    change e (l A) ∈ s at ha
    rwa [h] at ha
  · have f : Tendsto (fun a : K × K => a.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
    have g : Tendsto (fun a : K × K => a.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
    have pair : Tendsto (fun a : K × K => (e a.1,e a.2)) (𝓝 0) (𝓝 0) :=
      (ce.comp f).prodMk_nhds (ce.comp g)
    have sum : Tendsto (fun a : K × K => e a.1 + e a.2) (𝓝 0) (𝓝 0) := by
      simpa only [zero_add, Function.comp_def] using (ce.comp f).add (ce.comp g)
    filter_upwards [f.eventually le',g.eventually le',pair.eventually add,sum.eventually el]
      with a h₁ h₂ h₃ h₄
    change l (e a.1 + e a.2) = l (e a.1) + l (e a.2) at h₃
    change e (l (e a.1 + e a.2)) = e a.1 + e a.2 at h₄
    rw [h₃,h₁,h₂] at h₄
    exact h₄

local instance rankExpPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- In the completed-square parameter, transport the formal logarithm law
to actual points. Only neighbourhood statements are needed, also at 2 and 3. -/
theorem rankAnalyticExp (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (bernardiFibre W p)] [IsTopologicalAddGroup (bernardiFibre W p)]
    (origin : BernardiOrigin W p.val) (u : ℚ_[p.val] → bernardiFibre W p)
    (F : ℚ_[p.val] → ℚ_[p.val] → ℚ_[p.val]) :
    let T := fun A => bernardiProjectiveT W p.val (bernardiActualX W p.val A)
      (bernardiActualY W p.val A)
    let D := bernardiChartMap (algebraMap ℚ ℚ_[p.val]) d
    let a := bernardiAnalyticBuild D
    let l := bernardiInverseT p.val D
    Tendsto u (𝓝 0) (𝓝 0) →
    (∀ᶠ t in 𝓝 0, T (u t) = t) → (∀ᶠ A in 𝓝 0, u (T A) = A) →
    (∀ᶠ z : bernardiFibre W p × bernardiFibre W p in 𝓝 0,
      T (z.1+z.2) = F (T z.1) (T z.2)) →
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, l (F z.1 z.2) = l z.1 + l z.2) →
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
      (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
      ∀ᶠ z in 𝓝 0, a.t z = T (e z) := by
  intro T D a l cu tu ut hF hl
  have ct : Tendsto T (𝓝 0) (𝓝 0) :=
    bernardi_projective_t_tendsto W p.val origin.2.1 origin.2.2
  obtain ⟨hc,hz,hr,hi⟩ := bernardiInverseT_spec p.val D
  have cl : Tendsto l (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto
    rw [hz] at h
    exact h
  have ca : Tendsto a.t (𝓝 0) (𝓝 0) := by
    have h := (D.inverse p.val).1.continuousAt.tendsto
    rw [(D.inverse p.val).2.2.1] at h
    exact h
  let e := u ∘ a.t
  have ht : ∀ᶠ z in 𝓝 0, a.t z = T (e z) := (ca.eventually tu).mono fun _ h => h.symm
  suffices he : Filter.map e (𝓝 0) = 𝓝 0 ∧
      ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2 from
    ⟨e,he.1,he.2,ht⟩
  apply rankExpFromInverse e (l ∘ T) (cu.comp ca) (cl.comp ct)
  · filter_upwards [ht,hi] with x h hx
    change l (T (e x)) = x
    rw [← h]
    exact hx
  · filter_upwards [ct.eventually hr,ut] with A h ha
    exact (congrArg u h).trans ha
  · have pair : Tendsto (fun z : bernardiFibre W p × bernardiFibre W p =>
        (T z.1,T z.2)) (𝓝 0) (𝓝 0) :=
      (ct.comp (continuous_fst.tendsto _)).prodMk_nhds (ct.comp (continuous_snd.tendsto _))
    filter_upwards [hF,pair.eventually hl] with z h hz'
    exact (congrArg l h).trans hz'

end Q484.Height

#print axioms Q484.Height.rankAnalyticExp

