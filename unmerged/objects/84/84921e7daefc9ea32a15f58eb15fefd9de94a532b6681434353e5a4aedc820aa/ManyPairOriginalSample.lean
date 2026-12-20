import Q484.JointCrystal.ManyPairEvent
namespace Q484.JointCrystal
open Q484.Upper Q484.Height Q484.Crystal Q484.General Q484.CrystalFull
open Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 1500000
theorem manyPairOriginalSample {S : Type} [Fintype S] [DecidableEq S]
    {r b d l : ℕ} (_h : Fin d ≃ Q484.CrystalFull.Letter S) {e : Words S r} {v : Words S r → ℂ}
    {G : Set (Words S r → ℤ)} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hs : ∀ᶠ t in atTop, DenseSelectedAt e v G (2*r) l b (d^(2*r)) t (j t) (q t) (pool t)) :
    ∀ᶠ t in atTop,
    let F := stageSystem v G (d^(2*r)) (level b (d^(2*r))) (cutoff b) t (j t)
    let m := Q484.Main.sampledIndex F (pool t) (q t)
    let N := m^(2*r)
    ∀ [∀ l : ↥(pool t), Fact l.val.Prime] [NeZero N] (hq : q t ∣ N)
        (hl : ∀ l : ↥(pool t), l.val ∣ N)
        (W : ∀ l : ↥(pool t), Submodule (ZMod l.val) (Words S r → ZMod l.val))
        (hc : ∀ l : ↥(pool t), IsCompl (reducedEquationLattice l.val F) (W l))
        (graph : ∀ l : ↥(pool t), W l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
    let S₀ := samplingSubgroup e (pool t) hq hl (fun j => pulledGraph (hc j) (graph j))
    S₀.index = m ∧ ¬ l ∣ m ∧ ∀ [Fintype S₀], sampledBounds v m (2*r) N S₀ := by
  filter_upwards [hs] with t sel
  intro F m N primes nz hq hl W hc graph S₀
  obtain ⟨_,_,_,_,_,_,_,_,sampling⟩ := sel.sampling
  obtain ⟨hi,hp,hbnd⟩ := sampling _ (fun j => pulledGraph_complement (hc j) (graph j))
  exact ⟨hi,hp,by intro inst; exact hbnd⟩
#print axioms manyPairOriginalSample
end Q484.JointCrystal
