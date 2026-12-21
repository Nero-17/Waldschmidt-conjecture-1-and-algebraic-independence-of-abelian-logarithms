import Q484.Spectral.WeightedNetwork
import Q484.Spectral.LaurentNodes
namespace Q484.Spectral
open scoped Classical
set_option maxHeartbeats 1800000

theorem actualWeightedZ29 {J : Type} [Fintype J] (s d t L b : ℕ)
    (C H : J → Type)
    [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (c : J → Polynomial GaussianInt)
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ)
    (hM : ∀ v w i, i < s → entryDegreeLE (M v w i) (m v))
    (hl : ∀ v, entryDegreeLE (left v) (l v)) (hr : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (c v).natDegree + t * (l v + s*m v + r v) ≤ 2*L)
    :
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    ∃ w : Fin (2*L+1) → ℂ, grouped s d t Z =
      ∑ k : (Fin (2*L+1) × Bool) × J,
        let z := laurentNodes L k.1.1
        let f := if k.1.2 then gaussianPlus else gaussianMinus
        (w k.1.1 / 2) • ((gaussianEval f L z (c k.2) * z ^ (t*(l k.2+s*m k.2+r k.2))) •
          chainOutput (fun u i => (M k.2 u i).map (gaussianEval f (m k.2) z))
            ((right k.2).map (gaussianEval f (r k.2) z))
            ((left k.2).map (gaussianEval f (l k.2) z))) := by
  intro p Z
  have hp (j : ChainEntries s d t) : (∑ v, p v j).natDegree ≤ 2*L := by
    suffices ∀ S : Finset J, (∑ v ∈ S, p v j).natDegree ≤ 2*L from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.sum_insert hv]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((weightedChain_degree (c v) (M v) (left v) (right v) (l v) (m v) (r v)
          (hM v) (hl v) (hr v) j).trans (budget v)) ih)
  obtain ⟨w, hw⟩ := gaussianInterpolate L b (laurentNodes L)
    (laurentNodes_injective L) (laurentNodes_ne_zero L)
  let V : Fin (2*L+1) × Bool → SiteTensor s d t :=
    fun k => (w k.1 / 2) • signedEvaluation (fun i => ∑ j, p j i) L (laurentNodes L k.1) k.2
  refine ⟨w, ?_⟩
  rw [Fintype.sum_prod_type]
  trans ∑ k, V k
  · funext y
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    unfold grouped Z
    rw [hw _ (hp _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [V, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, signedEvaluation,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    unfold V
    rw [signedEvaluation_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact congrArg (fun T : SiteTensor s d t => (w k.1 / 2) • T)
      (weightedChain_eval (t := t) (c v) (M v) (left v) (right v)
        L (l v) (m v) (r v) (laurentNodes L k.1) (laurentNodes_ne_zero L k.1) k.2)

#print axioms actualWeightedZ29
end Q484.Spectral
