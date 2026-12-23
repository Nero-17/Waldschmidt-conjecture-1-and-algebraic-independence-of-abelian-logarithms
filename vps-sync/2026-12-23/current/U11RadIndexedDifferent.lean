import JMapHeightU11RadActualEF
import JMapHeightU11RadOrdInteger
import Q484.HeightGrid.OrbitExponent

namespace Q484.Mixed
open NumberField Module UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private theorem indexedCount {R : Type} [CommRing R] [IsDedekindDomain R]
    (P I : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) (hi : I ≠ ⊥) :
    (normalizedFactors I).count P = multiplicity P I :=
  HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hi ⟨P, inferInstance, hp⟩

theorem u11RadIndexedDifferent (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    (T : Finset ℕ) (primes : ∀ q ∈ T, Nat.Prime q) :
    ∀ q ∈ T, ∀ w ∈ u11Index L q,
      (normalizedFactors (differentIdeal (𝓞 K) (𝓞 L))).count
        (u11Place L (u11Index L) (u11Enumerate L) q w) ≤
      u11RelativeIndex K L (u11Index L) (u11Enumerate L) q w - 1 +
      u11RelativeIndex K L (u11Index L) (u11Enumerate L) q w *
        (u11BaseIndex K L (u11Index L) (u11Enumerate L) q w *
          (finrank K L).factorization q) := by
  let W := u11Index L
  let E := u11Enumerate L
  intro q hq w hw
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hp : p ≠ ⊥ := by simp [p, (primes q hq).ne_zero]
  haveI : p.IsMaximal :=
    (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp (primes q hq)))).isMaximal hp
  let P := u11Place L W E q w
  have hP : P ∈ primesOverFinset p (𝓞 L) := by
    have hwW : w ∈ W q := hw
    unfold P u11Place
    split
    · exact (E q ⟨w,hwW⟩).property
    · exact False.elim (by contradiction)
  haveI : P.IsPrime := ((mem_primesOverFinset_iff hp _).mp hP).1
  haveI : P.LiesOver p := ((mem_primesOverFinset_iff hp _).mp hP).2
  have hV : P.under (𝓞 K) ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp _
  let v := P.under (𝓞 K)
  haveI : v.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal v p
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp _
  have hd : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hn := finrank_pos (R := K) (M := L)
  have hs : Ideal.span {(finrank K L : 𝓞 K)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast hn.ne')
  have ho := u11RadOrdInteger v (primes q hq) hn
  unfold u11IntegerOrder at ho
  rw [indexedCount v _ hV hs] at ho
  have hb := Q484.Height.orbit_different_exponent K L v P
  rw [ho, Nat.mul_add, Nat.mul_one] at hb
  change (normalizedFactors (differentIdeal (𝓞 K) (𝓞 L))).count P ≤
    v.ramificationIdx' P - 1 + v.ramificationIdx' P *
      ((Ideal.span {(q : ℤ)}).ramificationIdx' v * (finrank K L).factorization q)
  rw [indexedCount P _ hP0 hd, Ideal.ramificationIdx'_eq_ramificationIdx v P hV]
  omega

#print axioms u11RadIndexedDifferent
end Q484.Mixed
