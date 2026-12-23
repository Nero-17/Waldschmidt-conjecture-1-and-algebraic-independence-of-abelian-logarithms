import Q484.Geometry.LogLinear

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry.VectorExtension
noncomputable section
attribute [local instance] ambientTopology

variable {K L : Type} [Field K] [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {d : ℕ}
    (C : E.parameters (Fin d)) (good : E.goodParameters C)

variable [CharZero L] [CompleteSpace L] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/- After fixing the charts the same positive multiple works for every
local constraint. Its logarithm determines the original one by division. -/
set_option maxHeartbeats 1200000 in
include good in
theorem u3Scale (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (log : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C log)
    (x : E.points) {Idx : Type*} [Finite Idx]
    (W : Idx → Set (Fin d → L)) (hW : ∀ j, W j ∈ 𝓝 0) :
    ∃ exp : (Fin d → L) → E.ambientPoints L, ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin d → L) × (Fin d → L)), exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (E.ambientCoord C ∘ exp) (ContinuousLinearMap.id L (Fin d → L)) 0 ∧
      ∃ m : ℕ, 0 < m ∧ (∀ j, log (m • x) ∈ W j) ∧
        exp (log (m • x)) = restrictPoints E.total (fieldPointArrow K L) (m • x) ∧
        log x = (m : L)⁻¹ • log (m • x) := by
  obtain ⟨exp,he,h0,ha,hder,han⟩ := E.local_exp_all p L C good
  refine ⟨exp,he,h0,ha,hder,?_⟩
  let i := restrictPoints E.total (fieldPointArrow K L)
  obtain ⟨_,ultra,hc,integral⟩ := local_norm p L
  obtain ⟨s,_,hs0,hst,hts,_,_⟩ := Q484.Local.ambientInverse p E C ultra good
  have ht0 : E.ambientCoord C (0 : E.ambientPoints L) = 0 := by
    simpa only [hs0] using hts.self_of_nhds
  have hdom : (0 : E.ambientPoints L).toMul.left (⊥ : PrimeSpectrum L) ∈ C.U := by
    rw [← map_zero i]
    change (0 : E.points).toMul.left ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) ∈ C.U
    rw [Subsingleton.elim ((fieldSpecMap K L) (⊥ : PrimeSpectrum L)) (⊥ : PrimeSpectrum K)]
    exact C.he
  have hinj : ∃ U ∈ 𝓝 (0 : E.ambientPoints L), Set.InjOn (E.ambientCoord C) U := by
    refine ⟨{y | s (E.ambientCoord C y) = y}, hst, ?_⟩
    intro y hy z hz e
    exact Eq.trans (Eq.symm hy) ((congrArg s e).trans hz)
  have hnorm : ∀ y, ParameterLimit (K := L) p (E.ambientCoord C ∘ i) y (log y) := by
    rw [show E.ambientCoord C ∘ i = E.parameterValues C from funext (E.ambientCoord_extend C)]
    exact hn
  have hv := logarithm_on_local_exp p (Fact.out : p.Prime).pos hc integral i exp h0 ha
    (E.ambientCoord C) ht0 _ hder log hnorm
  have hw : ∀ᶠ z in 𝓝 (0 : Fin d → L), ∀ j, z ∈ W j :=
    eventually_all.mpr hW
  have him := local_exp_image exp (E.ambientCoord C) he h0
    (E.ambientCoord_continuousAt C 0 hdom) ht0 hinj (han C) hder _ (hv.and hw)
  obtain ⟨H,ho,hsub⟩ := E.regular_open_subgroup_basis p L C good _ him
  obtain ⟨m,hm,hx⟩ := E.cover_open_subgroup p H ho x
  have hy : i (m • x) ∈ H := by rw [map_nsmul]; exact hx
  obtain ⟨z,⟨hz,hz'⟩,heq⟩ := hsub hy
  have hzlog : log (m • x) = z := hz _ heq.symm
  refine ⟨m,hm,?_,?_,?_⟩
  · rw [hzlog]
    exact hz'
  · rw [hzlog]
    exact heq
  · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul L, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

end
end Q484.Geometry.VectorExtension
