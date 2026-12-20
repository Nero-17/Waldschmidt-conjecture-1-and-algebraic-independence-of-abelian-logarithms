import Q484.Criterion.NaturalSum
import Q484.Criterion.PathEntry

namespace Q484.JointCrystal
open Q484.Tensor Q484.Readout Q484.Spectral Q484.Smooth Q484.Criterion MvPolynomial

private theorem sumApplyMany {I J : Type*} [Fintype J] (s : Finset I)
    (f : I → EuclideanSpace ℂ J) (j : J) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert, hi, ih]

set_option maxHeartbeats 1400000 in
theorem many_arithmetic_evaluation {K F I J E V G σ P : Type} [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] [Fintype G] [Fintype P]
    (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
    (s : Finset V) (t steps : ℕ) (coord : I → J → E →L[ℂ] ℂ)
    (Y : V → G → (F →ₐ[ℚ] ℂ) → E) (lift : V → G → F)
    (hy : ∀ v ∈ s, ∀ i (φ : F →ₐ[K] ℂ) a b,
      coord a b (Y v i (conjEmbedding (φ.restrictScalars ℚ))) =
        star (coord a b (Y v i (φ.restrictScalars ℚ)))) :
    let L := ↥s × G × (F →ₐ[K] ℂ)
    let weight := fun k : L => k.2.2 (lift k.1.val k.2.1)
    ∀ (z : σ → ℂ) (a b : L → I × J → P → σ) (l r : L → I × J → P → Fin steps → σ)
    (_ : ∀ k : L, ∀ j : I × J, (∑ p, z (a k j p) * z (b k j p) *
      ∏ i, z (l k j p i) * z (r k j p i)) =
      coord j.1 j.2 (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ))),
    (∑ v ∈ s, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob coord t (Y v i τ)) =
    traceVector (fun j : (Fin t → I) × (Fin t → J) =>
      let y := eval₂ (Int.castRingHom ℂ) (Sum.elim weight z)
        (networkPower t (pathWeight σ) (pathEntry a b l r) (fun u => (j.1 u,j.2 u)))
      (y + star y).re) := by
  intro L weight z a b l r he
  ext j : 1
  let x := fun u => (j.1 u,j.2 u)
  let y := eval₂ (Int.castRingHom ℂ) (Sum.elim weight z)
    (networkPower t (pathWeight σ) (pathEntry a b l r) x)
  have eq : y = ∑ k : L, weight k * ∏ i, coord (j.1 i) (j.2 i)
      (Y k.1.val k.2.1 (k.2.2.restrictScalars ℚ)) := by
    change eval₂Hom (Int.castRingHom ℂ) (Sum.elim weight z)
      (∑ k : L, pathWeight σ k * ∏ i, pathEntry a b l r k (x i)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul,map_prod,show eval₂Hom (Int.castRingHom ℂ) (Sum.elim weight z)
      (pathWeight σ k) = weight k from pathWeight_eval weight z k]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pathEntry_eval a b l r weight z k (x i)).trans (he k (x i))
  have realPair : ((y + star y).re : ℂ) = y + star y := by apply Complex.ext <;> simp
  change _ = ((y + star y).re : ℂ)
  rw [realPair,eq,sumApplyMany,← Finset.sum_attach s]
  simp only [L,weight,Fintype.sum_prod_type,star_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sumApplyMany]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sumApplyMany,pairedProlongation_sum ii hi]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change (φ (lift v.val i) * ∏ k, coord (j.1 k) (j.2 k) (Y v.val i (φ.restrictScalars ℚ))) +
    star (φ (lift v.val i)) * (∏ k, coord (j.1 k) (j.2 k)
      (Y v.val i (conjEmbedding (φ.restrictScalars ℚ)))) = _
  simp only [hy v.val v.property i,star_mul,star_prod,mul_comm]

end Q484.JointCrystal
