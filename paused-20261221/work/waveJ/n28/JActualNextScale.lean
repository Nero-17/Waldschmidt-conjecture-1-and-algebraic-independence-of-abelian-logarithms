import J26CommonScale

namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping Q484.Readout
open scoped Classical

/-- The actual common stage and its auxiliary prime simultaneously determine
the scale, the height bound and the prime avoiding the residue characteristic. -/
theorem n26_selected_common_scale_coprime {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b : ℕ} (hp : p.Prime) (hb : 0 < b) :
    let d := Fintype.card (Fin k → Letter ι)
    ∃ j q : ℕ → ℕ,
      let F := fun i => stageSystem k τ U v d (level b d) (cutoff b) i (j i)
      let P := fun i => primeWindowSet (window b i (j i))
      let m := fun i => sampledIndex (F i) (P i) (q i)
      Tendsto (fun i => stageSize d (level b d i) (j i)) atTop atTop ∧
      Tendsto m atTop atTop ∧ PaperScale m (fun i => degree b i (j i)) ∧
      (fun i => Real.log ((2:ℝ)^count b i (j i))) =o[atTop]
        (fun i => Real.log (degree b i (j i) : ℝ)) ∧
      ∀ᶠ i in atTop, ¬ p ∣ q i ∧ SelectedAt k τ U v p b d i (j i) (q i) ∧
        (q i).Prime ∧ p < q i ∧ (∀ l ∈ P i, l < q i) ∧
        stageSize d (level b d i) (j i) ≤ m i ∧
        m i ≤ 2 * stageSize d (level b d i) (j i) ∧ 0 < (m i)^k := by
  intro d
  obtain ⟨j,q,hN,scale,height,hs⟩ := n26_selected_common_scale hk hτ U v hp hb
  refine ⟨j,q,hN,?_,scale,height,?_⟩
  · refine tendsto_atTop_mono' atTop ?_ hN
    filter_upwards [hs] with i hi
    exact hi.2.2.2.2.1
  · filter_upwards [hs] with i hi
    refine ⟨?_,hi⟩
    intro hd
    rcases (Nat.dvd_prime hi.2.1).mp hd with hh | hh
    · exact hp.ne_one hh
    · exact (ne_of_lt hi.2.2.1) hh

end Q484.Scales
