import Q484.JointCrystal.ManyArithmeticPerturb
import Q484.Criterion.PairedSampleError
import Q484.Criterion.NaturalSum
import Q484.Criterion.PathEntry

namespace Q484.JointCrystal
open Q484.Tensor Q484.Readout Q484.Spectral Q484.Smooth Q484.Criterion MvPolynomial

private theorem sumApplyFrob {I J : Type*} [Fintype J] (s : Finset I)
    (f : I → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

set_option maxHeartbeats 1400000 in
theorem many_arithmetic_frob {K F I J E V G : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] [Fintype G]
    (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
    (s : Finset V) (t : ℕ) (coord : I → J → E →L[ℂ] ℂ)
    (Y : V → G → (F →ₐ[ℚ] ℂ) → E) (lift : V → G → F)
    (hy : ∀ v ∈ s, ∀ i (φ : F →ₐ[K] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ)))) :
    let L := ↥s × G × (F →ₐ[K] ℂ)
    let weight := fun k : L => k.2.2 (lift k.1.val k.2.1)
    let X := fun k : L => fun j : I × J => coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ))
    let T := fun M : L → I × J → ℂ => fun j : (Fin t → I) × (Fin t → J) =>
      ∑ k, weight k * ∏ i, M k (j.1 i,j.2 i)
    ∀ (M : L → I × J → ℂ) {B ε C : ℝ}, 1 ≤ B → 0 ≤ ε →
      (∀ k, ‖weight k‖ ≤ C) → (∀ k j, ‖X k j‖ + ε ≤ B) → (∀ k j, ‖X k j - M k j‖ ≤ ε) →
      ‖(∑ v ∈ s, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
        τ (lift v i) • sampleTensorFrob coord t (Y v i τ)) -
        traceVector (fun j => (T M j + star (T M j)).re)‖ ≤
        Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) *
          (2 * (Fintype.card L * (C * (t * ε * B ^ t)))) := by
  intro L weight X T M B ε C hB hε hc hx he
  have eqX : (∑ v ∈ s, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
        τ (lift v i) • sampleTensorFrob coord t (Y v i τ)) =
        traceVector (fun j => (T X j + star (T X j)).re) := by
    ext j : 1
    let y := T X j
    have eq : y = ∑ k : L, weight k * ∏ i, coord (j.1 i) (j.2 i)
        (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)) := rfl
    have realPair : ((y + star y).re : ℂ) = y + star y := by apply Complex.ext <;> simp
    change _ = ((y + star y).re : ℂ)
    rw [realPair,eq,sumApplyFrob,← Finset.sum_attach s]
    simp only [L,weight,Fintype.sum_prod_type,star_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sumApplyFrob]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumApplyFrob,pairedProlongation_sum ii hi]
    refine Finset.sum_congr rfl fun φ _ => ?_
    change (φ (lift v.val i) * ∏ k, coord (j.1 k) (j.2 k) (Y v.val i (φ.restrictScalars ℚ))) +
      star (φ (lift v.val i)) * (∏ k, coord (j.1 k) (j.2 k)
        (Y v.val i (conjEmbedding (φ.restrictScalars ℚ)))) = _
    simp only [hy v.val v.property i,star_mul,star_prod,mul_comm]
  
  
  rw [eqX]
  exact pairedSampleError (T X) (T M) (fun j =>
    many_weighted_perturb weight X M hB hε hc hx he (fun i => (j.1 i,j.2 i)))
end Q484.JointCrystal
