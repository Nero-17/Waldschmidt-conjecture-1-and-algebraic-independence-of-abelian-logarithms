import JUNSevenPlane
import JPNSevenChart

namespace Q484.Curve
open Polynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem n7_specialize_relation_at (t u : K) (ht : Transcendental F t)
    (P : Polynomial (Polynomial F)) (hp : P ≠ 0)
    (hz : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom u = 0) :
    ∃ Q : K[X], Q ≠ 0 ∧ Q.eval u = 0 ∧
      ∀ i, ∃ p : F[X], aeval t p = Q.coeff i := by
  let f := (aeval t : F[X] →ₐ[F] K).toRingHom
  refine ⟨P.map f, ?_, ?_, ?_⟩
  · intro e
    apply hp
    ext i
    rw [coeff_zero]
    by_contra hn
    apply ht
    refine ⟨P.coeff i, hn, ?_⟩
    change f (P.coeff i) = 0
    rw [← coeff_map, e, coeff_zero]
  · rw [eval_map]
    exact hz
  · intro i
    refine ⟨P.coeff i, ?_⟩
    rw [coeff_map]
    rfl

theorem n7_minimal_relation_at (t u : K) (ht : Transcendental F t)
    (h : Algebra.trdeg F K ≤ 1) :
    ∃ P : K[X], P ≠ 0 ∧ P.eval u = 0 ∧
      (∀ i, ∃ p : F[X], aeval t p = P.coeff i) ∧
      ∀ Q : K[X], Q ≠ 0 → Q.eval u = 0 →
        (∀ i, ∃ p : F[X], aeval t p = Q.coeff i) → P.natDegree ≤ Q.natDegree := by
  classical
  have ex : ∃ n : ℕ, ∃ P : K[X], P ≠ 0 ∧ P.eval u = 0 ∧
      (∀ i, ∃ p : F[X], aeval t p = P.coeff i) ∧ P.natDegree = n := by
    obtain ⟨R, hr, hz⟩ := n7_pair_relation t u h
    obtain ⟨P, hp, he, hc⟩ := n7_specialize_relation_at t u ht R hr hz
    exact ⟨_, P, hp, he, hc, rfl⟩
  obtain ⟨P, hp, he, hc, hd⟩ := Nat.find_spec ex
  refine ⟨P, hp, he, hc, ?_⟩
  intro Q hq hz ha
  rw [hd]
  exact Nat.find_min' ex ⟨Q, hq, hz, ha, rfl⟩

theorem n7_fraction_relation_at (t u : K) (ht : Transcendental F t)
    (h : Algebra.trdeg F (FractionRing K) ≤ 1) :
    ∃ Q : K[X], Q ≠ 0 ∧ Q.eval u = 0 ∧
      ∀ i, ∃ p : F[X], aeval t p = Q.coeff i := by
  obtain ⟨R, hr, hz⟩ := n7_pair_relation_fraction_direct t u h
  exact n7_specialize_relation_at t u ht R hr hz
end Q484.Curve
