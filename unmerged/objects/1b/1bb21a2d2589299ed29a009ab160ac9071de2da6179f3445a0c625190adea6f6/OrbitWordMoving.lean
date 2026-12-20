import Q484.HeightFull.OrbitGridUnit
import Q484.QuantFull.OrbitMoving

namespace Q484.Height
open Q484.QuantTheta Q484.MovingCompare Q484.Stopping Q484.Tensor Q484.Readout
open Q484.Main Q484.Crystal Q484.Upper
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem orbitGridRelabel {κ : Type} [Fintype κ] [DecidableEq κ] {k d N : ℕ}
    (e : Fin d ≃ κ) (S : AddSubgroup ((Fin k → κ) → ZMod N)) (A : CoordinateAut κ N) :
    let idx := Equiv.arrowCongr (Equiv.refl (Fin k)) e
    relabelGroup (orbitGridUnit e A) (S.map (permute idx N).toAddMonoidHom) =
      (S.map (orderedTensor (ZMod N) κ k A).toAddEquiv.toAddMonoidHom).map
        (permute idx N).toAddMonoidHom := by
  intro idx
  unfold relabelGroup
  rw [AddSubgroup.map_map, AddSubgroup.map_map]
  congr 1
  apply AddMonoidHom.ext
  intro v
  funext w
  change tensorRelabel k (orbitGridUnit e A) (v ∘ idx) w =
    orderedTensor (ZMod N) κ k A v (e ∘ w)
  rw [orbitGridUnit_tensor]
  have h : (fun y : Fin k → κ => (v ∘ idx) (e.symm ∘ y)) = v := by
    funext y
    exact congrArg v (show idx (e.symm ∘ y) = y by
      funext i; change e (e.symm (y i)) = y i; simp)
  rw [h]

variable {I J Γ : Type} [Fintype (Col I J)] [DecidableEq (Col I J)] [Group Γ]
  {k d m b w : ℕ} {θ D η ε : ℝ}
  (e : Fin d ≃ Col I J) (v : Col I J → ℂ)
  (F : Set (MarkWord I J k → ℤ))
  (S : AddSubgroup (MarkWord I J k → ZMod (m^k)))
  (σ : Γ →* CoordinateAut (Col I J) (m^k))
  (hw : 0 < w) (basis : Module.Basis (Fin w) ℤ (rationalLattice (equationSpace ℚ F)))
  (hcost : D ^ (η + (1+θ) * exponent d k * k * w) * (∏ i, ‖(basis i).val‖) ≤ (b : ℝ))
  (hdist : Metric.infDist (pureCoordinates k v) (equationSpace ℂ F : Set _) ≤ ε)
  (hε : Real.sqrt (Fintype.card (Fin k → Fin d) : ℝ) * ε ≤
    (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ ((1+θ) * exponent d k))))

include hw hcost hdist hε in
theorem orbitWordMoving (γ : Γ)
    (hfreq : FrequencyBudget (S.map (wordRepresentation k σ γ).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral (m^k))) b) :
    let idx := Equiv.arrowCongr (Equiv.refl (Fin k)) e
    moving θ (m := m) (S.map (permute idx (m^k)).toAddMonoidHom)
      (fun g => orbitGridUnit e (σ g)) (v ∘ e) D η γ := by
  intro idx
  refine ⟨pull idx (equationSpace ℚ F),?_,(permuteDist idx F hdist).trans hε⟩
  rw [orbitGridRelabel]
  refine ⟨w,hw,basis.map (latticeEquiv idx (equationSpace ℚ F)),?_⟩
  rw [permutedIndex]
  have hi := hfreq.1
  rw [← rationalLattice_equations F] at hi
  have hp : (∏ i, ‖((basis.map (latticeEquiv idx (equationSpace ℚ F))) i).val‖) ≤
      ∏ i, ‖(basis i).val‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro i _
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro t
    exact norm_le_pi_norm (basis i).val (idx t)
  have heq : (∏ i, ‖((basis.map (latticeEquiv idx (equationSpace ℚ F))) i).val‖) =
      ∏ i, ‖(basis i).val‖ := by
    refine le_antisymm hp (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
    intro i _
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro t
    obtain ⟨u,rfl⟩ := idx.surjective t
    exact norm_le_pi_norm ((basis.map (latticeEquiv idx (equationSpace ℚ F))) i).val u
  rw [heq]
  exact hcost.trans (Nat.cast_le.mpr hi)

include hw hcost hdist hε in
theorem orbitWordCount [Fintype Γ] (bound : ℝ)
    (hcount : ((Finset.univ.filter (fun γ : Γ => γ ≠ 1 ∧
      moving θ (m := m) (S.map (permute (Equiv.arrowCongr (Equiv.refl (Fin k)) e)
        (m^k)).toAddMonoidHom) (fun g => orbitGridUnit e (σ g)) (v ∘ e) D η γ)).card : ℝ) < bound)
    (s : Finset Γ) (hs : ∀ γ ∈ s, γ ≠ 1 ∧ FrequencyBudget
      (S.map (wordRepresentation k σ γ).toAddEquiv.toAddMonoidHom)
      ((integralSolutions F).toAddSubgroup.map (reduceIntegral (m^k))) b) :
    (s.card : ℝ) < bound := by
  refine lt_of_le_of_lt (Nat.cast_le.mpr (Finset.card_le_card ?_)) hcount
  intro γ hγ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs γ hγ).1,
    orbitWordMoving e v F S σ hw basis hcost hdist hε γ (hs γ hγ).2⟩

#print axioms orbitGridRelabel
#print axioms orbitWordMoving
#print axioms orbitWordCount
end Q484.Height

