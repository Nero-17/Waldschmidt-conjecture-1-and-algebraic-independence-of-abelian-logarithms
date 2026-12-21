import JPackSelectedGoodWindow
namespace Q484.Scales
open Filter Asymptotics Q484.Main Q484.Stopping Q484.JointCrystal Q484.Readout Q484.Upper
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem selected_conditioned_graph {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) {p b d : ℕ} (hp : p.Prime)
    (hd : d = Fintype.card (Fin k → Letter ι)) (hb : 0 < b) {C : ℝ} (hC : 0 ≤ C)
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
        (∀ l : Nat.Primes, l.val ∈ P i → ∀ t, G t l ∧
          (a t : ZMod l.val) ≠ 0 ∧ (2 : ZMod l.val) ≠ 0) ∧
      PhysicalWindow (auxU k (m i)) (m i) (degree b i (j i)) (1/(b:ℝ))
        (((m i):ℝ)*smoothR (m i)^C) (((m i):ℝ)*smoothR (m i)^(C+1)) ∧
      0 < (N i) ∧ ∀ [NeZero (N i)] (haux : q i ∣ (N i)) (hdv : ∀ l : ↥(P i), l.val ∣ (N i))
        (B : ∀ l : ↥(P i), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
        (hB : ∀ l : ↥(P i), IsCompl (reducedEquationLattice l.val (F i)) (B l))
        (z : ∀ l : ↥(P i), B l →ₗ[ZMod l.val] reducedEquationLattice l.val (F i)),
        let S := samplingSubgroup e (P i) haux hdv (fun l => pulledGraph (hB l) (z l))
        S.index = (m i) ∧ ¬ p ∣ (m i) ∧ ∀ [Fintype S], sampledBounds (sample k τ U v) (m i) k (N i) S := by
  obtain ⟨j,q,hscale,htop,hheight,hs⟩ := selected_good_window hk hτ U v hp hd hb a ha hg
  refine ⟨j,q,hscale,htop,hheight,?_⟩
  have hsel : ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i) :=
    hs.mono fun _ h => h.1
  filter_upwards [hs,selected_node_window hk hb hsel hC] with i hi hw
  exact ⟨hi.1,hi.2.1,hi.2.2,hw.2.2.2⟩

end Q484.Scales
