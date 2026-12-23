import JMapHeightU11RadActualEF
import JMapHeightU11RadActualTower
import JMapHeightU11RadNormBound

namespace Q484.Mixed
open NumberField Module Q484.Division UniqueFactorizationMonoid IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

theorem u11RadIndexedNorm (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    (T : Finset ℕ) (primes : ∀ q ∈ T, Nat.Prime q) (hu : unramifiedOutside K L T)
    (bound : ∀ q ∈ T, ∀ w ∈ u11Index L q,
      (normalizedFactors (differentIdeal (𝓞 K) (𝓞 L))).count
        (u11Place L (u11Index L) (u11Enumerate L) q w) ≤
      u11RelativeIndex K L (u11Index L) (u11Enumerate L) q w - 1 +
      u11RelativeIndex K L (u11Index L) (u11Enumerate L) q w *
        (u11BaseIndex K L (u11Index L) (u11Enumerate L) q w *
          (finrank K L).factorization q)) :
    Q484.Division.rootDiscr L ≤ Q484.Division.rootDiscr K * ↑(finrank K L) * ↑(∏ q ∈ T, q) := by
  let W := u11Index L
  let E := u11Enumerate L
  let P := u11Place L W E
  let D := differentIdeal (𝓞 K) (𝓞 L)
  have eval (q w : ℕ) (hw : w ∈ W q) : P q w = (E q ⟨w,hw⟩).val := by
    exact dif_pos hw
  have maximal (q : ℕ) (hq : q ∈ T) : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp (primes q hq)))).isMaximal (by simp [(primes q hq).ne_zero])
  have above : ∀ q ∈ T, ∀ w ∈ W q, (P q w).IsMaximal ∧
      (P q w).LiesOver (Ideal.span {(q : ℤ)}) := by
    intro q hq w hw
    let p : Ideal ℤ := Ideal.span {(q : ℤ)}
    haveI : p.IsMaximal := maximal q hq
    have hp : p ≠ ⊥ := by simp [p, (primes q hq).ne_zero]
    have hm : P q w ∈ primesOverFinset p (𝓞 L) := by
      rw [eval q w hw]
      exact (E q ⟨w,hw⟩).property
    haveI : (P q w).IsPrime := ((mem_primesOverFinset_iff hp _).mp hm).1
    haveI : (P q w).LiesOver p := ((mem_primesOverFinset_iff hp _).mp hm).2
    exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal (P q w) p, inferInstanceAs ((P q w).LiesOver p)⟩
  have unique : ∀ q ∈ T, Set.InjOn (P q) (W q : Set ℕ) := by
    intro q _ w hw z hz he
    rw [eval q w hw, eval q z hz] at he
    exact congrArg Subtype.val ((E q).injective (Subtype.ext he))
  have cover : ∀ q ∈ T, ∀ p : Ideal (𝓞 L), p.IsMaximal →
      p.LiesOver (Ideal.span {(q : ℤ)}) → ∃ w ∈ W q, P q w = p := by
    intro q hq p hm hl
    haveI := maximal q hq
    have hp : Ideal.span {(q : ℤ)} ≠ ⊥ := by simp [(primes q hq).ne_zero]
    have mem : p ∈ u11Above L q :=
      (mem_primesOverFinset_iff hp _).mpr ⟨hm.isPrime, hl⟩
    obtain ⟨w, hw⟩ := (E q).surjective ⟨p,mem⟩
    exact ⟨w.val,w.property,(eval q w.val w.property).trans (congrArg Subtype.val hw)⟩
  obtain ⟨ef,pos⟩ := u11RadActualEF K L W E T primes
  refine u11RadNormBound K L T primes W (u11BaseIndex K L W E)
    (u11RelativeIndex K L W E) (u11Residue L W E)
    (fun q w => (normalizedFactors D).count (P q w)) ef bound
    (fun q hq w hw => (pos q hq w hw).1) ?_
  have tower := u11RadActualTower K L T hu W P above unique cover
  refine tower.trans ?_
  congr 2
  apply Finset.prod_congr rfl
  intro q hq
  apply congrArg (fun n : ℕ => q ^ n)
  apply Finset.sum_congr rfl
  intro w hw
  haveI := maximal q hq
  haveI := (above q hq w hw).1
  haveI := (above q hq w hw).2
  exact congrArg (fun n : ℕ => (normalizedFactors D).count (P q w) * n)
    (Ideal.inertiaDeg'_eq_inertiaDeg (Ideal.span {(q : ℤ)}) (P q w)).symm

#print axioms u11RadIndexedNorm
end Q484.Mixed
