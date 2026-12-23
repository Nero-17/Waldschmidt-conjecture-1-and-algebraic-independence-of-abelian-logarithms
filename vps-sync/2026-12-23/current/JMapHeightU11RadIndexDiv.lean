import JMapHeightU11RadActualEF
import Mathlib.NumberTheory.RamificationInertia.Galois

open NumberField IsDedekindDomain Module
namespace Q484.Mixed
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]

theorem u11RadIndexDiv (v : Ideal (𝓞 K)) (w : Ideal (𝓞 L))
    [v.IsPrime] [w.IsPrime] [w.LiesOver v] (hv : v ≠ ⊥) :
    v.ramificationIdx' w ∣ finrank K L := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v (𝓞 L) (L ≃ₐ[K] L)
  rw [IsGaloisGroup.card_eq_finrank (L ≃ₐ[K] L) K L,
    Ideal.ramificationIdxIn_eq_ramificationIdx v w (L ≃ₐ[K] L)] at h
  rw [Ideal.ramificationIdx'_eq_ramificationIdx v w hv, ← h]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem u11RadRelativeIndexDiv (W : ℕ → Finset ℕ)
    (E : ∀ q, ↥(W q) ≃ ↥(u11Above L q)) (q : ℕ) (hq : q.Prime)
    (w : ℕ) (hw : w ∈ W q) :
    u11RelativeIndex K L W E q w ∣ finrank K L := by
  classical
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hp : p ≠ ⊥ := by simp [p, hq.ne_zero]
  haveI : p.IsMaximal :=
    (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp hq))).isMaximal hp
  let P := u11Place L W E q w
  have hP : P ∈ primesOverFinset p (𝓞 L) := by
    simpa only [P, u11Place, dif_pos hw] using (E q ⟨w,hw⟩).property
  haveI : P.IsPrime := ((mem_primesOverFinset_iff hp _).mp hP).1
  haveI : P.LiesOver p := ((mem_primesOverFinset_iff hp _).mp hP).2
  have hV : P.under (𝓞 K) ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp _
  exact u11RadIndexDiv K L (P.under (𝓞 K)) P hV

#print axioms u11RadRelativeIndexDiv
end
end Q484.Mixed
