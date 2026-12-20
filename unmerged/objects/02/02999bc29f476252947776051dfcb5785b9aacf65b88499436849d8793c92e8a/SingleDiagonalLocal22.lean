import Q484.HeightFull.Rank61SingleDiagonal
import Q484.HeightFull.ChosenTowerLocal
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection Q484.Upper
open Q484.Local Q484.Division WeierstrassCurve.Affine Q484.Crystal
open Q484.Smooth Q484.AddChange Q484.Mixed Q484.Signed.Direct Q484.Readout
open Q484.CrystalFull Q484.Height.ComplexFactor Q484.Height.SigmaPeriods
open Q484.Geometry Q484.MovingCompare Q484.HeightFull Q484.PositiveSection
open Q484.Height.MarkedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency true

theorem singleDiagonalLocal22 {I F B K A D : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [Field A] [Algebra A F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F)
    (keep : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F)
    (W : WeierstrassCurve.Affine A) (φ : D → Point (W.baseChange F)) (orig : I → D)
    (u t : ∀ i : I, upperMarks i → A)
    (hu : ∀ i (j : upperMarks i), markedX (φ (orig j.val)) = algebraMap A F (u i j))
    (ht : ∀ i (j : upperMarks i), markedY (φ (orig j.val)) = algebraMap A F (t i j))
    (h : chosenTowerLocal p e lab coordinates roots σ n z g series
      (fun i => (markedX (φ (orig i)))⁻¹) (fun i => markedY (φ (orig i))) keep values tor) :
    let c := fun i => (gridAffineX W (φ (orig i)))⁻¹
    (∀ i, c i = algebraMap A F ((u i ⟨i,le_rfl⟩)⁻¹)) ∧
    chosenTowerLocal p e lab coordinates roots σ n z g series c
      (algebraMap A F ∘ fun i => t i ⟨i,le_rfl⟩) keep values tor := by
  intro c
  obtain ⟨hx,hy,hc⟩ := rank61SingleDiagonal W φ orig (fun i j => orig j.val)
    (fun _ _ => rfl) u t hu ht orig id Function.injective_id (fun _ => rfl)
  refine ⟨hc, ?_⟩
  have ex : c = fun i => (markedX (φ (orig i)))⁻¹ := funext hx
  have ey : (algebraMap A F ∘ fun i => t i ⟨i,le_rfl⟩) = fun i => markedY (φ (orig i)) := funext hy
  rw [ex, ey]
  exact h
#print axioms singleDiagonalLocal22
end Q484.JointCrystal
