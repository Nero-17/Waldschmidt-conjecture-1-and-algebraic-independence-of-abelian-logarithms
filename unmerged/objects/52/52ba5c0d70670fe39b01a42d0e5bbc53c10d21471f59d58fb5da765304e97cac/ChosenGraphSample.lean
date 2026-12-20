import Q484.HeightFull.MarkedOrbitTransformBasis
import Q484.HeightFull.OrbitWordSample
import Q484.QuantFull.PermuteSample
namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners
open Q484.Readout Q484.Main Q484.FourierCut Q484.QuantTheta Q484.OneEquation Q484.General
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 8192

theorem chosenGraphSample {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q m d : ℕ} [NeZero (m^k)]
    (sel : m = sampledIndex F P q ∧ ConditionedAt e h F P p k n q)
    (hq : q ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
    (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
    (compl : ∀ l, IsCompl (reducedEquationLattice l.val F) (B l))
    (z : ∀ l, B l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
    (ix : (Fin k → Fin d) ≃ κ) :
    let S := samplingSubgroup e P hq hd (fun l => pulledGraph (compl l) (z l))
    let S' := S.map (permute ix (m^k)).toAddMonoidHom
    S'.index = m ∧ ∀ [Fintype S'], sampledBounds (h ∘ ix) m k (m^k) S' := by
  intro S S'
  obtain ⟨_,hi,hs⟩ := Q484.Height.orbitWordSample sel hq hd B compl z
  refine ⟨(S.index_map_equiv (permute ix (m^k))).trans hi,?_⟩
  intro ft
  exact permuteSample ix (S:=S) hs
#print axioms chosenGraphSample
end Q484.MovingCompare
