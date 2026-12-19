import Q484.Signed.PoitouLength
import Q484.Signed.ElementaryLength

namespace Q484.Signed
open UniqueFactorizationMonoid
open scoped ENat

variable {R A B X Y : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

theorem katoFourTermGenerator36 (i : A →ₗ[R] B) (j : B →ₗ[R] X) (k : X →ₗ[R] Y)
    (hi : Function.Injective i) (hij : Function.Exact i j)
    (hjk : Function.Exact j k) (hk : Function.Surjective k)
    {a b g : R} (ha : IsLocalCharacteristic A a) (hb : IsLocalCharacteristic B b)
    (hg : IsLocalCharacteristic Y g) :
    ∃ ξ : R, IsLocalCharacteristic X ξ ∧ b * g = ξ * a := by
  obtain ⟨⟨hi',hij',hj'⟩,⟨hj'',hjk',hk'⟩⟩ := pt_image_sequences i j k hi hij hjk hk
  have eqn (q : R) (hq : Irreducible q) (P : Ideal R) [P.IsPrime] (hp : P = Ideal.span {q}) :
      ((normalizedFactors (b * g)).count (normalize q) : ℕ∞) =
        Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl X) +
          ((normalizedFactors a).count (normalize q) : ℕ∞) := by
    rw [normalizedFactors_mul hb.1 hg.1, Multiset.count_add, Nat.cast_add,
      ← hb.2 q hq P hp, ← hg.2 q hq P hp, ← ha.2 q hq P hp,
      localLength_add P.primeCompl i j.rangeRestrict hi' hij' hj',
      localLength_add P.primeCompl j.range.subtype k hj'' hjk' hk']
    ac_rfl
  have sub : normalizedFactors a ≤ normalizedFactors (b * g) := by
    apply Multiset.le_iff_count.mpr
    intro q
    by_cases h : q ∈ normalizedFactors a
    · have hq := irreducible_of_normalized_factor q h
      let P := Ideal.span {q}
      letI : P.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
      have e := eqn q hq P rfl
      rw [normalize_normalized_factor q h] at e
      have l : ((normalizedFactors a).count q : ℕ∞) ≤ ((normalizedFactors (b * g)).count q : ℕ∞) := by
        rw [e]
        exact le_add_self
      exact_mod_cast l
    · rw [Multiset.count_eq_zero.mpr h]
      exact Nat.zero_le _
  have dvd : a ∣ b * g :=
    (dvd_iff_normalizedFactors_le_normalizedFactors ha.1 (mul_ne_zero hb.1 hg.1)).mpr sub
  obtain ⟨ξ,hξ⟩ := dvd
  have hn : ξ ≠ 0 := by
    intro hz
    exact mul_ne_zero hb.1 hg.1 (by rw [hξ,hz,mul_zero])
  rw [mul_comm a ξ] at hξ
  refine ⟨ξ, ⟨hn, ?_⟩, hξ⟩
  intro q hq P hP hp
  have e := eqn q hq P hp
  rw [hξ, normalizedFactors_mul hn ha.1, Multiset.count_add, Nat.cast_add] at e
  generalize Module.length (Localization P.primeCompl) (LocalizedModule P.primeCompl X) = m at e ⊢
  cases m with
  | top => simp at e
  | coe n =>
    have h : (normalizedFactors ξ).count (normalize q) + (normalizedFactors a).count (normalize q) =
        n + (normalizedFactors a).count (normalize q) := by exact_mod_cast e
    exact_mod_cast (Nat.add_right_cancel h).symm

theorem katoPTGenerator36 [Module.IsTorsionFree R A] (rank : Module.rank R A = 1)
    (f : A →ₗ[R] R) (j : R →ₗ[R] X) (k : X →ₗ[R] Y)
    (hfj : Function.Exact f j) (hjk : Function.Exact j k)
    (hk : Function.Surjective k) (z : A) (hz : f z ≠ 0)
    {h g : R} (hh : IsLocalCharacteristic (A ⧸ R ∙ z) h)
    (hg : IsLocalCharacteristic Y g) :
    ∃ ξ : R, IsLocalCharacteristic X ξ ∧ f z * g = ξ * h := by
  obtain ⟨u,v,_,_,hu,huv,hvk,hs⟩ :=
    quotient_signed_exact f j k (ptInjective rank f z hz).1 hfj hjk hk z
  exact katoFourTermGenerator36 u v k hu huv hvk hs hh (isLocalCharacteristic_cyclic hz) hg

#print axioms katoPTGenerator36
end Q484.Signed
