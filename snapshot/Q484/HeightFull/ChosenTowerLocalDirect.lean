import Q484.HeightFull.ChosenTowerLocalTransfer
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem chosenTowerLocalDirect {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)
    {C : Type} [AddCommGroup C] (lab' : killedBy N C ≃+ ZMod N × ZMod N)
    (coord' : C → Fin 3 → F) (φ : B →+ C)
    (hl : ∀ a, φ (lab.symm a).val = (lab'.symm a).val)
    (hc : ∀ a, coordinates (lab.symm a).val = coord' (lab'.symm a).val)
    (h : chosenTowerLocal p e lab' coord' roots σ n z g series c t ok values tor) :
    chosenTowerLocal p e lab coordinates roots σ n z g series c t ok values tor := by
  refine chosenTowerLocalTransfer p e lab coordinates roots σ n z g series c t ok values tor
    lab' coord' φ hl ?_ ?_ h
  · intro w i
    exact hl _
  · intro w
    funext j
    rcases j with _ | (⟨i,r⟩ | _)
    · rfl
    · rcases i with i | (i | i) <;> exact congrFun (hc _) r
    · rfl
#print axioms chosenTowerLocalDirect
end Q484.Signed.Direct
