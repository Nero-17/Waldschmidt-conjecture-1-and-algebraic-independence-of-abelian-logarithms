import U11ActualRadicalDiscriminant
import Q484.Mixed.BoundedStage
import Q484.JointCrystal.Entry75JinEtale
import Q484.HeightGrid.OrbitUnramified

namespace Q484.Mixed
open NumberField Q484.Division
open scoped Classical NumberField
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000

private theorem actualLocalModel11 {K F : Type} [Field K] [Field F]
    [NumberField K] [NumberField F] [Algebra K F] {S B : Finset ℕ} {N : ℕ}
    (un : unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors)) :
    ∀ q : ℕ, q.Prime → q ∉ S → q ∉ B → ¬ q ∣ N →
      ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal], v.LiesOver (Ideal.span {(q : ℤ)}) →
      ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver v],
        let := Localization.AtPrime.algebraOfLiesOver v w
        Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  intro q hq hs hb hn v hv hvq w hw hwv
  have out : q ∉ (S ∪ B) ∪ N.primeFactors := by
    intro mem
    rcases Finset.mem_union.mp mem with h | h
    · exact (Finset.mem_union.mp h).elim hs hb
    · exact hn (Nat.mem_primeFactors.mp h).2.1
  exact Q484.JointCrystal.entry75JinIndex v w (un q hq out v hv hvq w hw hwv)

/-- The exceptional primes of the marked units are fixed before the level.
Both local models and the two discriminant estimates use the same radical field. -/
theorem u11ActualEtaleInputs {K Ω T : Type} [Field K] [Field Ω] [NumberField K]
    [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] [Fintype T]
    (a : T → Kˣ) (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) (d : ℕ) :
    ∃ B : Finset ℕ, (∀ q ∈ B, Nat.Prime q) ∧
      (∀ q ∈ S ∪ B, Nat.Prime q) ∧
      ∀ (D : IntermediateField K Ω) [NumberField D] [Normal K D] [FiniteDimensional K D]
        (N : ℕ), 0 < N → Module.finrank K D ≤ N ^ d →
        unramifiedOutside K D (S ∪ N.primeFactors) →
        (∀ x : Ω, x ^ N = 1 → x ∈ D) →
        ∃ y : T → Ωˣ, (∀ i, (y i : Ω)^N = algebraMap K Ω (a i : K)) ∧
          let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
          let hDF : D ≤ F := le_sup_left
          letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
          ∃ _nf : NumberField F, FiniteDimensional K F ∧ Normal K F ∧ D ≤ F ∧
            IsGalois K F ∧ IsScalarTower ℚ K F ∧ IsScalarTower ℚ D F ∧ IsGalois D F ∧
            Module.finrank K F ≤ Module.finrank K D * N ^ Fintype.card T ∧
            Module.finrank K F ≤ N ^ (d + Fintype.card T) ∧
            unramifiedOutside K F ((S ∪ B) ∪ N.primeFactors) ∧
            (∀ q : ℕ, q.Prime → q ∉ S → q ∉ B → ¬ q ∣ N →
              ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal], v.LiesOver (Ideal.span {(q : ℤ)}) →
              ∀ w : Ideal (𝓞 F), ∀ [w.IsMaximal] [w.LiesOver v],
                let := Localization.AtPrime.algebraOfLiesOver v w
                Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w)) ∧
            fwDifferentBound K F ((S ∪ B) ∪ N.primeFactors) ∧
            unramifiedOutside D F (B ∪ N.primeFactors) ∧
            Q484.Division.rootDiscr F ≤ Q484.Division.rootDiscr D * ↑(Module.finrank D F) *
              ↑(∏ q ∈ B ∪ N.primeFactors, q) ∧
            (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤
              divisionBoundConstant K (S ∪ B) * (N : ℝ) ^ (d + Fintype.card T + 1) ∧
            ∃ z : T → Fˣ, (∀ i, ((z i : F) : Ω) = (y i : Ω)) ∧
              ∀ i, z i ^ N = Units.map (algebraMap K F).toMonoidHom (a i) := by
  obtain ⟨b,c,B,ha,primeB,hex⟩ := primeSupport a
  have primes : ∀ q ∈ S ∪ B, Nat.Prime q := fun q h =>
    (Finset.mem_union.mp h).elim (hS q) (primeB q)
  refine ⟨B,primeB,primes,?_⟩
  intro D _ _ _ N hn hd hu hμ
  obtain ⟨y,eq,rest⟩ := u11ActualRadicalDiscriminant D S B primeB N hn hu hμ a b c
    (fun i => (ha i).2.2) hex
  let F := D ⊔ IntermediateField.adjoin K (Set.range (fun i => (y i : Ω)))
  have hDF : D ≤ F := le_sup_left
  letI : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  obtain ⟨nf,hf,normal,inc,deg,un,tower,galRel,unRel,_,rd,roots⟩ := rest
  letI : NumberField F := nf
  haveI : FiniteDimensional K F := hf
  haveI : Normal K F := normal
  haveI : IsGalois K F := by constructor <;> infer_instance
  haveI : IsScalarTower ℚ K F := by infer_instance
  have total : Module.finrank K F ≤ N ^ (d + Fintype.card T) := by
    rw [pow_add]
    exact deg.trans (Nat.mul_le_mul_right _ hd)
  have fw := Q484.Height.orbit_different_bound K F ((S ∪ B) ∪ N.primeFactors)
  exact ⟨y,eq,nf,hf,normal,inc,inferInstanceAs (IsGalois K F),
    inferInstanceAs (IsScalarTower ℚ K F),tower,galRel,deg,total,un,
    actualLocalModel11 (K := K) (F := F) (S := S) (B := B) (N := N) un,
    fw,unRel,rd,division_bound_of_unramified K F (S ∪ B) N _ hn total
      (inferInstanceAs (IsGalois K F)) primes un fw,roots⟩

#print axioms u11ActualEtaleInputs
end Q484.Mixed
