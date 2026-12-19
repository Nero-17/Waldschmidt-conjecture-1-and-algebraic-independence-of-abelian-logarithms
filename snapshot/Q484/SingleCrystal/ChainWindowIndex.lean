import Q484.General.DenseSelection
import Q484.Stopping.PulledGraph
namespace Q484.JointCrystal
open Q484.Main Q484.Stopping
open scoped Classical

theorem chainWindowIndex {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {F : Set (κ → ℤ)} {pool : Finset ℕ}
    [∀ l : ↥pool, Fact l.val.Prime] {p k n q : ℕ}
    (hs : ConditionedAt e x F pool p k n q)
    (haux : q ∣ sampledIndex F pool q ^ k)
    (hd : ∀ l : ↥pool, l.val ∣ sampledIndex F pool q ^ k)
    (C : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (h : ∀ l, IsCompl (reducedEquationLattice l.val F) (C l))
    (z : ∀ l, C l →ₗ[ZMod l.val] reducedEquationLattice l.val F) :
    (samplingSubgroup e pool haux hd (fun l => pulledGraph (h l) (z l))).index =
      sampledIndex F pool q := by
  obtain ⟨_,_,_,_,_,_,_,_,run⟩ := hs
  exact (run _ (fun l => pulledGraph_complement (h l) (z l))).1

#print axioms chainWindowIndex
end Q484.JointCrystal
