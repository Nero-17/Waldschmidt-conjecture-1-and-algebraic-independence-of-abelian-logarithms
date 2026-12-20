import Q484.JointCrystal.ManyRealCostInertia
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
variable [IsGalois K L]

open IsLocalRing
open NumberField hiding rootDiscr
include d in
theorem many_real_cost_all (ell : ∀ i, (E i).IsElliptic)
    (loc : ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
      (w : Ideal (𝓞 F)) [w.IsMaximal],
      ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsIntegrallyClosed O)
        (_ : IsLocalRing O) (_ : Algebra (𝓞 F) O) (_ : Algebra O F)
        (_ : IsScalarTower (𝓞 F) O F) (_ : IsFractionRing O F) (_ : IsLocalization.AtPrime O w),
        (∀ x ∈ w, residue O (algebraMap (𝓞 F) O x) = 0) ∧
        ∀ (W : WeierstrassCurve O) (N : ℕ), (N : 𝓞 F) ∉ w →
          ∀ P : (W.map (algebraMap O F)).toAffine.Point, P ≠ 0 → N • P = 0 →
          ∃ a : O, algebraMap O F a = Q484.Crystal.affineCoords _ P false)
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
  choose T ht good using fun i => @many_real_cost_inertia K L _ _ _ _ _ _ (E i) (ell i) loc
  let S := S₀ ∪ Finset.univ.biUnion T
  have hS : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact hs p h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ht i p hi
  refine ⟨S, Finset.subset_union_left, hS, ?_⟩
  intro n inst D _ _ _ b hd hD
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



