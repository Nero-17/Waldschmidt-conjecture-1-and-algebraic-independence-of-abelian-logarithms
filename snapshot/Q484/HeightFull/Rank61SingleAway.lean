import Q484.HeightFull.Rank61SingleSampleFees
import Q484.HeightFull.Rank61SingleBadFold
import Q484.SignedFull.DirectPsiChainNodeCost

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.JointCrystal Finset NumberField Q484.Local
open scoped Classical
set_option maxHeartbeats 2000000

theorem rank61SingleAway {I J F A : Type} [Fintype I] [Field F] [NumberField F]
    {d D N p c : ℕ} [NeZero N] (e : Fin d ≃ SingleCol I J) (f : Fin D ≃ Col I J)
    (t : Fin (p^2) ↪ ZMod N × ZMod N) (recv : Finset (FinitePlace F))
    (coord : (Fin D → ZMod N) → A → F) (b : FinitePlace F → ℝ)
    (bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N))
    (hb : ∀ v ∉ recv, ∀ r, ∑ i, (bad v i r).card ≤ c)
    (away : ∀ v ∉ recv, ∀ y, curveBoxChartKeep f (bad v) y → ∀ i, v (coord y i) ≤ Real.exp (b v)) :
    ∀ v ∉ recv, ∀ x : Fin d → ZMod N, ((univ.map (rank61SingleSample e t)).filter fun y =>
      ¬ ∀ i, v (coord ((x+y) ∘ e.symm ∘ collapseCol ∘ f) i) ≤ Real.exp (b v)).card ≤ c := by
  intro v hv x
  let except := univ.filter fun y : Fin d → ZMod N =>
    ¬ ∀ i, v (coord (y ∘ e.symm ∘ collapseCol ∘ f) i) ≤ Real.exp (b v)
  have cut := rank61SingleSampleFees e t (fun _ : Unit => rank61SingleBadFold (bad v))
    (fun _ r => (rank61SingleBadFold_card (bad v) r).trans (hb v hv r)) (fun _ => except)
    (fun _ y hy h => (mem_filter.mp h).2 (away v hv _ (rank61SingleBadFold_keep e f (bad v) y hy))) () x
  refine le_trans (card_le_card ?_) cut
  intro y hy
  obtain ⟨hu,hn⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hu,mem_filter.mpr ⟨mem_univ _,hn⟩⟩

#print axioms rank61SingleAway
end Q484.HeightGrid