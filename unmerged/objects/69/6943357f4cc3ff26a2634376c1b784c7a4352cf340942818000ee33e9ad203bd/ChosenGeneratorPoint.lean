import Q484.HeightFull.ChosenGeneratorSamples
import Q484.HeightFull.ChosenGridScale
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {I B F : Type} [LinearOrder I] [AddCommGroup B] [Field F]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (root : ZMod N → F)
local notation "G" => Multiplicative (Fin d → ZMod N)

def chosenGeneratorBase (w : Col I (PairIndex I) → ZMod N) :
    I ⊕ (Fin 2 ⊕ Fin 2) → B :=
  Sum.elim (fun i => (β.symm ((columnSplit I N w).1.2.1 i)).val)
    (Sum.elim (orbitPurePoint β w true) (orbitPurePoint β w false))

def chosenGeneratorPoint (y : G) : ChosenGenerator I (PairIndex I) → F :=
  let w := y.toAdd ∘ e.symm
  let t := (columnSplit I N w).1
  fun j => match j with
  | .inl _ => (t.1.val : F) / N
  | .inr (.inl (i,r)) => coord (chosenGeneratorBase β w i) r
  | .inr (.inr (j,b)) => if b then root (t.2.2 j) else (root (t.2.2 j))⁻¹

theorem chosenGeneratorPoint_map (σ : F →+* ℂ) (y : G) :
    σ ∘ chosenGeneratorPoint e β coord root y =
      chosenGeneratorPoint e β (fun x r => σ (coord x r)) (σ ∘ root) y := by
  funext j
  rcases j with _ | (⟨i,r⟩|⟨j,b⟩)
  · simp only [Function.comp_apply, chosenGeneratorPoint, map_div₀, map_natCast]
  · rfl
  · cases b <;> simp [chosenGeneratorPoint]

#print axioms chosenGeneratorPoint_map
end
end Q484.HeightGrid
