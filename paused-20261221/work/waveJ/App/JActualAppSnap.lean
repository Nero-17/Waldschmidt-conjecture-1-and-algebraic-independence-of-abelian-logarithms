import JOrdinaryAppInsert
import Q484.Spectral.LatticeMesh
import Q484.Spectral.LatticeBoundaryBits
namespace Q484.Spectral
open Q484.Unnumbered20 Real
open scoped Classical
attribute [local instance] FixedPorts.positive

set_option maxHeartbeats 1400000 in
theorem actualSnappedUniform {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (V : (∀ i, latticeBoundaryAlphabet P i) → ℂ) (M : ℝ)
    (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    (bound : ∀ p : ↥(latticeLocations P) → T.Y,
      (∀ i j, T.dist (p i) (p j) ≤ cartesianLength
        (latticePhysical P x origin i) (latticePhysical P x origin j)) →
      T.cost _ p (latticeBoundaryAlphabet P) V ≤ M)
    (y : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → T.Y)
    (short : ∀ i j, T.dist (y i) (y j) ≤ cartesianLength i.val j.val) :
    T.cost _ y (incidenceBasis (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P))
      (incidenceTensor (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) V) ≤
      M + 2 * δ * ((∑ a, ((P a).sites.card : ℝ) * r * (P a).m) * (R:ℝ)^(r+2)) := by
  obtain ⟨m,_,_,metric,geo⟩ := ht.2
  have ext := Q484.Unnumbered.planeExtensionN6 T metric (Q484.Unnumbered.catPlaneN6 geo)
  obtain ⟨f,hf,hshort⟩ := @ext ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) _ (fun i => i.val) y short
  let p := f ∘ latticePhysical P x origin
  have hp := bound p (fun i j => hshort _ _)
  let snap := latticeMeshMap P x origin hR hδ
  have hgroup : T.cost _ y (incidenceBasis snap (latticeBoundaryAlphabet P))
      (incidenceTensor snap (latticeBoundaryAlphabet P) V) =
      T.cost _ (y ∘ snap) (latticeBoundaryAlphabet P) V := by
    convert completeOrdinaryInsertion T ht y snap (latticeBoundaryAlphabet P) V using 1 <;>
      congr 1 <;> exact Subsingleton.elim _ _
  refine hgroup.trans_le ?_
  by_cases hv : V = 0
  · rw [hv,ht.1.zero] at hp ⊢
    exact hp.trans (le_add_of_nonneg_right (by positivity))
  refine (ht.1.transport _ p (y ∘ snap) _ V hv).trans (add_le_add hp ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (latticeBoundaryBits P) (by positivity : 0 ≤ 2 * δ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ?_
  · change T.dist (f (latticePhysical P x origin i)) (y (snap i)) ≤ 2 * δ
    rw [← congrFun hf (snap i)]
    exact (hshort _ _).trans (latticeMeshMap_length P x origin hR hδ i)
  · haveI : Nonempty (latticeBoundaryAlphabet P i) := ⟨fun _ _ _ _ => 0⟩
    exact div_nonneg (log_nonneg (by exact_mod_cast
      (show 1 ≤ Fintype.card (latticeBoundaryAlphabet P i) from Fintype.card_pos)))
      (log_nonneg (by norm_num))

#print axioms actualSnappedUniform
end Q484.Spectral
