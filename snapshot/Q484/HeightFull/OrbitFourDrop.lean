import Q484.NodeVary.StoppingRelabel
import Q484.CompareFull.Four
namespace Q484.Height
open Q484.Tensor Q484.Stopping Q484.Upper Q484.MovingCompare Module
open Q484.CompareFull Q484.NodeVary
open scoped Classical
variable {d k N D m w : ℕ} {loss : ℝ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {direction : (Fin k → Fin d) → ℂ}
    (hi : ∀ (γ : CoordinateAut (Fin k → Fin d) N)
      (U : Submodule ℚ ((Fin k → Fin d) → ℚ)), finrank ℚ U < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index)
    (U : Submodule ℚ ((Fin k → Fin d) → ℚ)) (hu : finrank ℚ U < w)
    {n : ℕ} (hn : 0 < n) (basis : Module.Basis (Fin n) ℤ (rationalLattice U))
    (hb : ∀ i, ‖(basis i).val‖ ≤ loss)
    (hd : Metric.infDist (WithLp.toLp 2 direction)
      (complexSpace U : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤ (2:ℝ)^(-((m:ℝ)^4)))

include hi hu hn hb hd in
theorem orbitFourDrop (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    Four (relabelGroup g S) (D:ℝ) loss m direction :=
  ⟨U,n,hn,basis,hb,Nat.cast_le.mpr (stopping_relabel_index hi g U hu),hd⟩

include hi hu hn hb hd in
theorem orbitFourDropModels {V T G : Type}
    (models : V → T → G → (Matrix (Fin d) (Fin d) (ZMod N))ˣ → ((Fin k → Fin d) → ℂ) → Prop)
    (localize : ∀ v t σ, ∃ g, models v t σ g direction) :
    ∀ v t σ, ∃ g, ∃ y : (Fin k → Fin d) → ℂ,
      Four (relabelGroup g S) (D:ℝ) loss m y ∧ models v t σ g y := by
  intro v t σ
  obtain ⟨g,hg⟩ := localize v t σ
  exact ⟨g,direction,orbitFourDrop hi U hu hn basis hb hd g,hg⟩

#print axioms orbitFourDrop
#print axioms orbitFourDropModels
end Q484.Height
