import Mathlib
import Mathlib.NumberTheory.RamificationInertia.Basic
open NumberField IsDedekindDomain Module
namespace Q484.Mixed
noncomputable section
set_option maxHeartbeats 1800000
variable (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]

abbrev u11Above (q : ℕ) :=
  primesOverFinset (Ideal.span {(q : ℤ)}) (𝓞 L)

def u11Index (q : ℕ) := Finset.range (u11Above L q).card

def u11Enumerate (q : ℕ) : ↥(u11Index L q) ≃ ↥(u11Above L q) :=
  Finset.equivOfCardEq (by simp [u11Index])

variable (W : ℕ → Finset ℕ) (E : ∀ q, ↥(W q) ≃ ↥(u11Above L q))

def u11Place (q w : ℕ) : Ideal (𝓞 L) :=
  if h : w ∈ W q then (E q ⟨w,h⟩).val else ⊥

def u11Residue (q w : ℕ) :=
  (Ideal.span {(q : ℤ)}).inertiaDeg' (u11Place L W E q w)

variable [Algebra K L] [IsScalarTower ℚ K L]

def u11BaseIndex (q w : ℕ) :=
  (Ideal.span {(q : ℤ)}).ramificationIdx' ((u11Place L W E q w).under (𝓞 K))

def u11RelativeIndex (q w : ℕ) :=
  ((u11Place L W E q w).under (𝓞 K)).ramificationIdx' (u11Place L W E q w)

theorem u11RadActualEF (T : Finset ℕ) (primes : ∀ q ∈ T, Nat.Prime q) :
    (∀ q ∈ T, ∑ w ∈ W q, (u11RelativeIndex K L W E q w * u11BaseIndex K L W E q w) *
      u11Residue L W E q w = finrank ℚ L) ∧
    (∀ q ∈ T, ∀ w ∈ W q, 0 < u11BaseIndex K L W E q w ∧
      0 < u11RelativeIndex K L W E q w ∧ 0 < u11Residue L W E q w) := by
  classical
  suffices h : ∀ q ∈ T, (∑ w ∈ W q, (u11RelativeIndex K L W E q w *
      u11BaseIndex K L W E q w) * u11Residue L W E q w = finrank ℚ L) ∧
      ∀ w ∈ W q, 0 < u11BaseIndex K L W E q w ∧
        0 < u11RelativeIndex K L W E q w ∧ 0 < u11Residue L W E q w from
    ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩
  intro q hq
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have hp : p ≠ ⊥ := by simp [p, (primes q hq).ne_zero]
  haveI : p.IsMaximal :=
    (Ideal.isPrime_of_prime (Ideal.prime_span_singleton_iff.mpr
      (Nat.prime_iff_prime_int.mp (primes q hq)))).isMaximal hp
  have data (w : ℕ) (hw : w ∈ W q) :
      u11RelativeIndex K L W E q w * u11BaseIndex K L W E q w =
        p.ramificationIdx' (u11Place L W E q w) ∧
      0 < u11BaseIndex K L W E q w ∧ 0 < u11RelativeIndex K L W E q w ∧
      0 < u11Residue L W E q w := by
    let P := u11Place L W E q w
    have hP : P ∈ primesOverFinset p (𝓞 L) := by
      simpa only [P, u11Place, dif_pos hw] using (E q ⟨w,hw⟩).property
    haveI : P.IsPrime := ((mem_primesOverFinset_iff hp _).mp hP).1
    haveI : P.LiesOver p := ((mem_primesOverFinset_iff hp _).mp hP).2
    have hV : P.under (𝓞 K) ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp _
    refine ⟨(Nat.mul_comm _ _).trans
      (Ideal.ramificationIdx'_algebra_tower' p (P.under (𝓞 K)) P).symm, ?_, ?_,
      Ideal.inertiaDeg'_pos p P⟩
    · exact Nat.pos_of_ne_zero
        (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver (P.under (𝓞 K)) hp)
    · exact Nat.pos_of_ne_zero
        (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P hV)
  refine ⟨?_, fun w hw => (data w hw).2⟩
  rw [← Ideal.sum_ramification_inertia (𝓞 L) ℚ L hp, ← Finset.sum_attach,
    ← Finset.sum_attach (primesOverFinset p (𝓞 L))]
  apply Fintype.sum_equiv (E q)
  intro w
  rw [(data w.val w.property).1]
  simp only [u11Residue, u11Place, dif_pos w.property, p]
end
end Q484.Mixed
