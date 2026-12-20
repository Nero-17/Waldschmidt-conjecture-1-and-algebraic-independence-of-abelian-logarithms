import Q484.Main.SelectedSequence
import Q484.Stopping.PulledGraph

namespace Q484.Height
open Q484.Main Q484.Stopping
open scoped Classical

theorem orbit_graph_bounds {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q m : ℕ}
    (cond : ConditionedAt e h F P p k n q) (hm : m = sampledIndex F P q)
    (hq : q ∣ m ^ k) (hd : ∀ l : ↥P, l.val ∣ m ^ k)
    (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (B l))
    (z : ∀ l : ↥P, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F) :
    let S := samplingSubgroup e P hq hd (fun l => pulledGraph (hc l) (z l))
    S.index = m ∧ ¬ p ∣ m ∧ ∀ [NeZero (m^k)] [Fintype S], sampledBounds h m k (m^k) S := by
  subst m
  obtain ⟨_, _, _, _, _, _, _, _, run⟩ := cond
  exact run (fun l => pulledGraph (hc l) (z l))
    (fun l => pulledGraph_complement (hc l) (z l))

end Q484.Height
