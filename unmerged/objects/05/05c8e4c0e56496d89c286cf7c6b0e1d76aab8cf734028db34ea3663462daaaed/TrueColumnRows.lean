import Q484.MixedFull.TrueRowCosts
import Q484.QuantFull.PureColumnJoint

open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Geometry Q484.QuantTheta Q484.Readout Q484.Main Q484.Local Q484.CompareFull NumberField Q484.Smooth
set_option maxHeartbeats 4000000
variable {n dim l N m : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K F S : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
local notation "W" => FullGrid (Fin n ⊕ T) N

theorem trueColumnRows (J : ℕ) (freq : S → BoundedFrequency l m)
    (a : S → W → (Fin l → ℕ) → F)
    (bad : FinitePlace F → Finset W) (bad' : InfinitePlace F → Finset W)
    (H : ℝ) (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ)
    (ha : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u y j = z) H)
    (hf : ∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J → v (a u i k) ≤ f v)
    (hr : ∀ (v : InfinitePlace F) u i, i ∉ bad' v → ∀ k, (∑ j, k j) ≤ J → ‖v.embedding (a u i k)‖ ≤ r v) :
    let c := fun u y => torusJet (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
      (fun i => (pureColumnWeight e ιe (freq u) i : F))
    let b := fun u y => jetConvolution (a u y) (c u y)
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ b u y j = z)
      (H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) +
       Real.log ((Fintype.card (JetIndex l (J+1)) : ℝ) + 1))) ∧
    (∀ (v : FinitePlace F) u i, i ∉ bad v → ∀ k, (∑ j, k j) ≤ J →
      v (b u i k) ≤ f v * (v (J.factorial : F))⁻¹) ∧
    (∀ (v : InfinitePlace F) u i, i ∉ bad' v → ∀ k, (∑ j, k j) ≤ J →
      ‖v.embedding (b u i k)‖ ≤ (Fintype.card (JetIndex l (J+1)) : ℝ) * (r v * (max 1 (m:ℝ))^J)) := by
  intro c b
  refine ⟨?_,?_,?_⟩
  · intro y
    have hc : jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ c u y j = z)
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) := by
      refine (pureColumnJoint e ιe label m J).mono ?_ le_rfl
      rintro z ⟨u,j,hj,h⟩
      exact ⟨freq u,y,j,hj,h⟩
    refine (trueRowJoint (fun u => a u y) (fun u => c u y) (ha y) hc).mono ?_ le_rfl
    rintro z ⟨u,j,hj,h⟩
    exact ⟨u,j,hj,(),h⟩
  · intro v u i hi k hk
    exact trueRowFinite v (a u i) (c u i) (hf v u i hi)
      (rootJetFinite v _ _ (pureColumnWeight e ιe (freq u)) (NeZero.pos N)
        (pureColumnValue_pow e label i)) k hk
  · intro v u i hi k hk
    exact trueRowArch v.embedding (a u i) (c u i) (hr v u i hi)
      (rootJetArch v.embedding _ _ (pureColumnWeight e ιe (freq u)) (NeZero.pos N)
        (pureColumnValue_pow e label i) (pureColumnWeight_real e ιe (freq u))) k hk

#print axioms trueColumnRows
end Q484.Mixed

