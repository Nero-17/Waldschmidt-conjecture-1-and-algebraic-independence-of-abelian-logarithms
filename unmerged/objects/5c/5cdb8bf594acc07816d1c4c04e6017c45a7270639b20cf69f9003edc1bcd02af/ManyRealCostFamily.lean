import Q484.JointCrystal.ManyRealCostGood
import Q484.JointCrystal.ManyRealCostLayer
import Q484.JointCrystal.ManyRealCostSup
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout

open Q484.Division IntermediateField
variable [NeZero N] [IsGalois K L]

open IsLocalRing
variable [IsAlgClosed L]
include d in
theorem many_real_cost_family (ell : ∀ i, (E i).IsElliptic)
    (etale : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [HenselianLocalRing O] [IsAlgClosed (ResidueField O)] (W : WeierstrassCurve O)
      [W.IsElliptic] (N : ℕ), 0 < N → IsUnit (N : O) → JetModelEtaleTorsion W N)
    (S₀ : Finset ℕ) (hs : ∀ p ∈ S₀, Nat.Prime p) :
    ∃ S : Finset ℕ, S₀ ⊆ S ∧ (∀ p ∈ S, Nat.Prime p) ∧
    ∀ (N : ℕ) [NeZero N] (D : IntermediateField K L) [FiniteDimensional K D]
    [NumberField D] [IsGalois K D] (b : ℕ), Module.finrank K D ≤ N ^ b →
    unramifiedOutside K D (S₀ ∪ N.primeFactors) →
    ∃ (M : IntermediateField K L) (_ : FiniteDimensional K M) (_ : IsGalois K M)
      (_ : NumberField M) (_ : IsScalarTower ℚ K M),
      D ≤ M ∧ Module.finrank K M ≤ N ^ (b + 4 * (Fintype.card σ + 1)) ∧
      unramifiedOutside K M (S ∪ N.primeFactors) ∧
      (Module.finrank ℚ M : ℝ) + rootDiscr M ≤
        divisionBoundConstant K S * (N : ℝ) ^ (b + 4 * (Fintype.card σ + 1) + 1) ∧
        ∀ g : L ≃ₐ[K] L, g.restrictNormal M = 1 →
          ∀ i, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((E i).baseChange L)),
            g • x.val = x.val := by
  classical
  choose T ht good using fun i => @many_real_cost_good K L _ _ _ _ _ _ _ (E i) (ell i) etale
  let S := S₀ ∪ Finset.univ.biUnion T
  refine ⟨S, Finset.subset_union_left, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hs p h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ht i p hi
  intro n inst D _ _ _ b hd hD
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hs p h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ht i p hi
  apply many_real_cost_layer d n D S hS b hd
  · intro p hp hn
    exact hD p hp (fun h => hn (by simp only [S,Finset.mem_union] at h ⊢; tauto))
  intro i F _ hf p hp hn
  apply good i n (NeZero.pos n) F hf p hp
  intro h
  apply hn
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
  exact Finset.mem_union_right _ h
end
end Q484.JointCrystal
