import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Q484.CrystalFull
open Polynomial

variable {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]

def u15FixedSubfield (Ω : Type*) [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (r : ℕ) : Subfield Ω :=
  (iterateFrobenius Ω p r).eqLocusField (RingHom.id Ω)

private theorem u15FixedCard [IsAlgClosed Ω] (r : ℕ) (hr : 0 < r) :
    Finite (u15FixedSubfield Ω p r) ∧ Nat.card (u15FixedSubfield Ω p r) = p ^ r := by
  classical
  let P : Ω[X] := X ^ (p ^ r) - X
  have hq : 1 < p ^ r := Nat.one_lt_pow hr.ne' (Nat.Prime.one_lt (Fact.out : p.Prime))
  have hn : P ≠ 0 := X_pow_sub_X_ne_zero hq
  have hc : Fintype.card (P.rootSet Ω) = P.natDegree :=
    card_rootSet_eq_natDegree (galois_poly_separable p _ (dvd_pow (dvd_refl p) hr.ne'))
      (IsAlgClosed.splits _)
  have hm (x : Ω) : x ∈ u15FixedSubfield Ω p r ↔ x ∈ P.rootSet Ω := by
    rw [mem_rootSet_of_ne hn]
    change x ^ (p ^ r) = x ↔ aeval x P = 0
    simp [P, sub_eq_zero]
  let e : ↥(u15FixedSubfield Ω p r) ≃ ↥(P.rootSet Ω) :=
    Equiv.subtypeEquiv (Equiv.refl Ω) hm
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, hc]
  exact natDegree_X_pow_sub_X hq

private theorem u15FixedInclusion (k : Subfield Ω) [Finite k] {r s : ℕ}
    (hc : Nat.card k = p ^ r) (h : r ∣ s) : k ≤ u15FixedSubfield Ω p s := by
  classical
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hc
  obtain ⟨a, rfl⟩ := h
  intro x hx
  change x ^ (p ^ (r * a)) = x
  rw [pow_mul p, ← hc]
  exact congrArg (fun y : k => (y : Ω)) (FiniteField.pow_card_pow a (⟨x, hx⟩ : k))

/-- U15comm L2782–84: specialize to the original residue closure and k₀.
The original chain must supply the degree divisibility, then descend the
actual graph coefficients to the field at their common period. -/
theorem u15FiniteFixedSubfields [IsAlgClosed Ω] (k₀ : Subfield Ω) [Finite k₀]
    (r₀ n : ℕ) (_hr₀ : 0 < r₀) (hn : 0 < n)
    (hcard : Nat.card k₀ = p ^ r₀) (hd : r₀ ∣ n) :
    let k := fun l : ℕ => u15FixedSubfield Ω p (n * l)
    (∀ l x, x ∈ k l ↔ x ^ (p ^ (n * l)) = x) ∧
    (∀ l : ℕ, 0 < l → Finite (k l) ∧ Nat.card (k l) = p ^ (n * l) ∧ k₀ ≤ k l) ∧
    (∀ l l' : ℕ, 0 < l → l ∣ l' → k l ≤ k l') := by
  intro k
  refine ⟨fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro l hl
    obtain ⟨hf, hc⟩ := u15FixedCard (Ω := Ω) p (n * l) (Nat.mul_pos hn hl)
    exact ⟨hf, hc, u15FixedInclusion p k₀ hcard (dvd_mul_of_dvd_left hd l)⟩
  · intro l l' hl h
    obtain ⟨hf, hc⟩ := u15FixedCard (Ω := Ω) p (n * l) (Nat.mul_pos hn hl)
    letI : Finite (k l) := hf
    exact u15FixedInclusion p (k l) hc (Nat.mul_dvd_mul_left n h)

#print axioms u15FiniteFixedSubfields
end Q484.CrystalFull
