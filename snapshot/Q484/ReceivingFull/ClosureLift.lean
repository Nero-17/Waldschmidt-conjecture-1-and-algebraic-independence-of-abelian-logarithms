import Q484.OneEquation.GroundReceiver
import Q484.QuantFull.TowerPlaces

namespace Q484.ReceivingFull
open Q484.Signed Q484.Division Q484.Mixed Q484.OneEquation NumberField IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 2000000

theorem closure_lift {K L : Type} [Field K] [NumberField K] [NontriviallyNormedField L]
    [CharZero L] [CompleteSpace L] [IsAlgClosed L] [IsUltrametricDist L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (σ : K →ₐ[ℚ] L)
    (F : Type) [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hw : ∀ a ∈ place, ‖σ (a : K)‖ < 1)
    (v : ↥(primesOverFinset place (𝓞 F)))
    (ρ : ↥(cmBaseClosure p σ) →+* receiveField F p place v)
    (iso : Isometry ρ)
    (base : ∀ a, ρ (groundMap p σ a) =
      algebraMap F (receiveField F p place v) (algebraMap K F a)) :
    ∃ lift : receiveField F p place v →+* L, Isometry lift ∧
      (∀ z : cmBaseClosure p σ, lift (ρ z) = z.val) ∧
      ∀ a, lift (algebraMap F (receiveField F p place v) (algebraMap K F a)) = σ a := by
  letI := σ.toRingHom.toAlgebra
  obtain ⟨τ,e,j,he,hj,_,hjval,hbase⟩ := cm_base_receive_with_extension p σ F place hw v
  let lift := (closureField τ).val.toRingHom.comp e.symm.toRingHom
  have hi : Isometry lift := by
    suffices inv : Isometry e.symm from (closureField_isometry τ).comp inv
    apply Isometry.of_dist_eq
    intro a b
    rw [← he.dist_eq (e.symm a) (e.symm b),e.apply_symm_apply,e.apply_symm_apply]
  have hb (a : K) : lift (algebraMap F (receiveField F p place v) (algebraMap K F a)) = σ a := by
    rw [← hbase a]
    change (e.symm (e (j (cmBasePoint p σ a))) : L) = σ a
    rw [e.symm_apply_apply,hjval]
    rfl
  refine ⟨lift,hi,?_,hb⟩
  intro z
  apply eq_of_dist_eq_zero
  refine le_antisymm (le_of_forall_pos_lt_add ?_) dist_nonneg
  intro ε hε
  have hz : z.val ∈ closure (Set.range σ) := z.property
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hz (ε/2) (by positivity)
  have hdist : dist (lift (ρ z)) (σ a) = dist z.val (σ a) := by
    calc
      _ = dist (lift (ρ z)) (lift (ρ (groundMap p σ a))) := by rw [base,hb]
      _ = dist z (groundMap p σ a) := (hi.comp iso).dist_eq _ _
      _ = _ := rfl
  have ht := dist_triangle (lift (ρ z)) (σ a) z.val
  rw [hdist,dist_comm (σ a) z.val] at ht
  linarith

#print axioms closure_lift
end Q484.ReceivingFull
