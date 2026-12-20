import Q484.SignedFull.SingleExactChart22
namespace Q484.HeightFull
open Q484.HeightGrid Q484.Upper Q484.Crystal Q484.Height Q484.HeightDisk
open Q484.JointCrystal Q484.Height.MarkedProjection
open scoped Classical
set_option backward.isDefEq.respectTransparency true
theorem singlePaidCanonical22 {I : Type} [LinearOrder I] [Fintype I] {d D N : ℕ} [NeZero N]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {B G : Type} [AddCommGroup B] [AddCommGroup G]
    (e : Fin d ≃ SingleCol I (PairIndex I)) (idx : Fin D ≃ Col I (PairIndex I))
    (P Q : G) (hQ : N • Q = P)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (f : ZMod N → G → (Fin 2 → B) → (Fin 2 → B) → Prop)
    (chart : Finset (Multiplicative (Fin d → ZMod N)))
    (h : ∀ y, y ∈ chart ↔ ¬singleNodeRows e P Q hQ basis β f y.toAdd) :
    let pull := e.symm ∘ collapseCol ∘ idx
    let ok := manyNodeDoubleRows P Q hQ basis β β idx f
    chart = Finset.univ.filter (fun y => ¬ok (y.toAdd ∘ pull)) := by
  intro pull ok
  ext y
  simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]
  have he : (y.toAdd ∘ pull) ∘ idx.symm = (y.toAdd ∘ e.symm) ∘ collapseCol := by
    funext a
    simp [pull]
  unfold ok manyNodeDoubleRows
  dsimp only
  rw [he]
  simp only [singleNodeRows, pull, Function.comp_apply, Equiv.apply_symm_apply]
#print axioms singlePaidCanonical22
end Q484.HeightFull

