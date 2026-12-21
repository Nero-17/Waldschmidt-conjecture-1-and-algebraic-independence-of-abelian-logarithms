import Q484.Scales.Paper

namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping Q484.Readout
open scoped Classical

/-- The actual common stage and its auxiliary prime simultaneously determine
the scale, the height bound and the prime avoiding the residue characteristic. -/
theorem n26_selected_common_scale {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    let d := Fintype.card (Fin k → Letter ι)
    ∃ j q : ℕ → ℕ,
      let F := fun i => stageSystem k τ U v d (level b d) (cutoff b) i (j i)
      let P := fun i => primeWindowSet (window b i (j i))
      let m := fun i => sampledIndex (F i) (P i) (q i)
      Tendsto (fun i => stageSize d (level b d i) (j i)) atTop atTop ∧
      PaperScale m (fun i => degree b i (j i)) ∧
      (fun i => Real.log ((2:ℝ)^count b i (j i))) =o[atTop]
        (fun i => Real.log (degree b i (j i) : ℝ)) ∧
      ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i) ∧
        (q i).Prime ∧ p < q i ∧ (∀ l ∈ P i, l < q i) ∧
        stageSize d (level b d i) (j i) ≤ m i ∧
        m i ≤ 2 * stageSize d (level b d i) (j i) ∧ 0 < (m i)^k := by
  intro d
  obtain ⟨j,q,hN,_,hs⟩ := selected_sequence hk hτ U v hp (d := d) rfl hb
  obtain ⟨scale,height⟩ := selected_scales hb hs
  refine ⟨j,q,hN,scale,height,?_⟩
  filter_upwards [hs] with i hi
  obtain ⟨hq,hp',hl,lo,up,pos,_⟩ := hi.sampling
  exact ⟨hi,hq,hp',hl,lo,up,pos⟩

end Q484.Scales
