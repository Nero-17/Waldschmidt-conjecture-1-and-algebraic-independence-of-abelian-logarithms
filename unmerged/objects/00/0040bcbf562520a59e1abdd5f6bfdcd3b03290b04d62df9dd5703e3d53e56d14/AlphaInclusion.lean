import Q484.OneEquation.GroundReceiver

namespace Q484.OneEquation
open Q484.Signed Q484.Division NumberField IsDedekindDomain
open scoped Classical

theorem alphaInclusion {K Cp I : Type} [Field K] [NumberField K]
    [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp]
    [IsUltrametricDist Cp] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) {x₀ : I → Cp} (mem : ∀ i, x₀ i ∈ closure (Set.range σ))
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ v₀, ‖σ (a:K)‖ < 1)
    {F : Type} [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
    (point : ∀ v, I → receiveField F p v₀ v)
    (lift : ∀ v, receiveField F p v₀ v →+* Cp)
    (isom : ∀ v x, ‖lift v x‖ = ‖x‖)
    (hpoint : ∀ v i, lift v (point v i) = x₀ i)
    (hbase : ∀ v a, lift v (algebraMap F (receiveField F p v₀ v) (algebraMap K F a)) = σ a) :
    ∃ incl : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p v₀ v,
      (∀ v, Isometry (incl v)) ∧
      (∀ v a, incl v (groundMap p σ a) = algebraMap F (receiveField F p v₀ v) (algebraMap K F a)) ∧
      ∀ v i, incl v ⟨x₀ i,mem i⟩ = point v i := by
  obtain ⟨incl,iso,base⟩ := ground_receivers p σ v₀ hw₀ F
  refine ⟨incl,iso,base,?_⟩
  intro v i
  have hi : Isometry (lift v) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, isom]
  apply hi.injective
  rw [hpoint]
  apply eq_of_dist_eq_zero
  refine le_antisymm (le_of_forall_pos_lt_add ?_) dist_nonneg
  intro ε hε
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp (mem i) (ε/2) (by positivity)
  have hdist : dist (lift v (incl v ⟨x₀ i,mem i⟩)) (σ a) = dist (x₀ i) (σ a) := by
    calc
      _ = dist (lift v (incl v ⟨x₀ i,mem i⟩)) (lift v (incl v (groundMap p σ a))) := by rw [base,hbase]
      _ = dist (⟨x₀ i,mem i⟩ : cmBaseClosure p σ) (groundMap p σ a) := (hi.comp (iso v)).dist_eq _ _
      _ = _ := rfl
  have ht := dist_triangle (lift v (incl v ⟨x₀ i,mem i⟩)) (σ a) (x₀ i)
  rw [hdist, dist_comm (σ a) (x₀ i)] at ht
  linarith

#print axioms alphaInclusion
end Q484.OneEquation
