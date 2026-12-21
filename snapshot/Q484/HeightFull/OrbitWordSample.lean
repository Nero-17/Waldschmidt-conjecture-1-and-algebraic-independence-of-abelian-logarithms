import Q484.OneEquation.GraphSamples

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation
open scoped Classical

theorem orbitWordSample {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q m : ℕ} [NeZero (m^k)]
    (sel : m = sampledIndex F P q ∧ ConditionedAt e h F P p k n q)
    (hq : q ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
    (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
    (compl : ∀ l, IsCompl (reducedEquationLattice l.val F) (B l))
    (z : ∀ l, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F) :
    let S := samplingSubgroup e P hq hd (fun l => pulledGraph (compl l) (z l))
    m ≤ 2 * n ∧ S.index = m ∧ sampledBounds h m k (m^k) S := by
  obtain ⟨rfl,cond⟩ := sel
  obtain ⟨hi,_,hs⟩ := graph_samples cond hq hd B compl z
  exact ⟨cond.2.2.2.2.1, hi, hs⟩

#print axioms orbitWordSample
end Q484.Height
