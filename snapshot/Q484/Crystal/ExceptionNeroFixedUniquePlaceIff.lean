import Q484.Division.MarkedPlace
import Q484.Division.Receive

namespace Q484.Crystal.NeroFirstCopy
open NumberField IsDedekindDomain Q484.Division

theorem fixedUniquePlaceIff {L E : Type} [Field L] [NumberField L]
    [NormedField E] [IsUltrametricDist E] (τ : L →+* E)
    (K : Type) [Field K] [NumberField K] [Algebra L K]
    [Fact (Nat.Prime 3)] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {((3 : ℕ) : ℤ)})] (hv₀ : v₀ = markedPlace τ)
    (v : ↥(primesOverFinset v₀ (𝓞 K))) (x : 𝓞 L) :
    ‖algebraMap K (receiveField K 3 v₀ v) (algebraMap L K (algebraMap (𝓞 L) L x))‖ < 1 ↔
      ‖τ (algebraMap (𝓞 L) L x)‖ < 1 := by
  haveI := placeAbove_liesOver (NeZero.ne v₀) v
  have he : markedPlace (algebraMap K (receiveField K 3 v₀ v)) = v.val := by
    apply (markedPlace_isMaximal _ (Fact.out : Nat.Prime 3)
      (receive_norm_cast K 3 v₀ v)).eq_of_le (placeAbove_maximal (NeZero.ne v₀) v).ne_top
    intro a ha
    rw [mem_markedPlace] at ha
    by_contra hn
    rw [receive_unit K 3 v₀ v a hn] at ha
    exact (lt_irrefl _ ha)
  rw [← IsScalarTower.algebraMap_apply (𝓞 L) L K,
    IsScalarTower.algebraMap_apply (𝓞 L) (𝓞 K) K,
    ← mem_markedPlace, he, ← mem_markedPlace, ← hv₀]
  exact (Ideal.mem_of_liesOver v.val v₀ x).symm

#print axioms fixedUniquePlaceIff
end Q484.Crystal.NeroFirstCopy
