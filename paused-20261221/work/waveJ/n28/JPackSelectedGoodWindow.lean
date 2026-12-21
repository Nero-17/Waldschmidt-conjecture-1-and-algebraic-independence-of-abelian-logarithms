import Q484.Scales.SelectedPaper
import Q484.Scales.Negligible
import Q484.Stopping.NodeWindow
import JPackN24

namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping Q484.JointCrystal Q484.Readout
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem selected_good_window {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card (Fin k → Letter ι)) (hb : 0 < b)
    {I : Type} [Finite I] (a : I → ℤ) (ha : ∀ t, a t ≠ 0)
    {G : I → Nat.Primes → Prop} (hg : ∀ t, ∀ᶠ l in cofinite, G t l) :
    ∃ j q : ℕ → ℕ,
      let F := fun i => stageSystem k τ U v d (level b d) (cutoff b) i (j i)
      let P := fun i => primeWindowSet (window b i (j i))
      let m := fun i => sampledIndex (F i) (P i) (q i)
      let D := fun i => degree b i (j i)
      let N := fun i => m i ^ k
      let e := fun _ : Fin k => (Sum.inl () : Letter ι)
      PaperScale m D ∧ Tendsto N atTop atTop ∧
      ((fun i => Real.log (leastBasisHeight (F i) : ℝ)) =o[atTop] (fun i => Real.log (D i : ℝ))) ∧
      ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i) ∧
        OperatorConditioned e (sample k τ U v) (F i) (P i) p k (q i) ∧
        ∀ l : Nat.Primes, l.val ∈ P i → ∀ t, G t l ∧
          (a t : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0 := by
  obtain ⟨j,q,hscale,htop,hheight,hs⟩ := selected_paper_sequence hk hτ U v hp hd hb
  refine ⟨j,q,hscale,htop,hheight,?_⟩
  have hsel : ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i) :=
    hs.mono fun _ h => h.1
  have hy := window_top_stages hb (hsel.mono fun _ h => h.stage)
  have lower : ∀ᶠ i in atTop, ∀ l ∈ primeWindowSet (window b i (j i)), window b i (j i) ≤ l :=
    (selected_node_window hk hb hsel (C := 0) le_rfl).mono fun _ h => h.2.2.1
  filter_upwards [hs,curve_window_pair_scale_finite hy lower a ha hg] with i hi hl
  exact ⟨hi.1,hi.2,hl⟩

end Q484.Scales
