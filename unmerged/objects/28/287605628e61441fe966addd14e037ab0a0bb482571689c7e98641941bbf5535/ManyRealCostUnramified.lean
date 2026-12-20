import Q484.JointCrystal.CurveLiftKernel
import Q484.HeightGrid.OrbitUnramified

namespace Q484.JointCrystal
open Q484.Division

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  {ι : Type} {G : ι → Type} [∀ i, AddCommGroup (G i)]
  [∀ i, DistribMulAction (L ≃ₐ[K] L) (G i)]
  (M : IntermediateField K L) [NumberField M] [IsGalois K M] [FiniteDimensional K M]
  {N : ℕ} {S : Finset ℕ}

theorem many_real_cost_unramified (Q : ∀ i, G i)
    (fixed : ∀ i, ∀ g : L ≃ₐ[K] L, g • (N • Q i) = N • Q i)
    (ker : M.fixingSubgroup = ⨅ i, divStabilizer K L N (Q i))
    (hN : 0 < N)
    (good : ∀ i, ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N (Q i)) →
      unramifiedOutside K D (S ∪ N.primeFactors)) :
    unramifiedOutside K M (S ∪ N.primeFactors) := by
  apply unramifiedOutside_of_inertia
  intro q hq hs v hv hvq w hw hwv σ hσ y
  have hfix : σ.liftNormal L ∈ M.fixingSubgroup := by
    rw [ker, Subgroup.mem_iInf]
    intro i
    exact curve_lift_kernel M (Q i) (fixed i) (by rw [ker]; exact iInf_le _ i)
      (good i) hN q hq hs v hv hvq w hw hwv σ hσ
  apply (algebraMap M L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ y.property

end Q484.JointCrystal
