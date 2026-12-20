import Q484.Crystal.ExceptionNeroFirstCMShiftNatDivN7
import Mathlib.RingTheory.Localization.Integral
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
theorem firstCMShiftValSepN7 {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]
    (B : ValuationSubring L) [CharP (ResidueField B) 3]
    (x y : B) (eq : ∀ n : ℕ, algebraMap B (B ⧸ Ideal.span ({(3:B)^(n+1)} : Set B)) x =
      algebraMap B (B ⧸ Ideal.span ({(3:B)^(n+1)} : Set B)) y) : x = y := by
  have hd (n : ℕ) : (3:B)^n ∣ x-y := by
    cases n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n =>
      apply Ideal.mem_span_singleton.mp
      exact Ideal.Quotient.eq.mp (eq n)
  haveI : Algebra.IsAlgebraic ℤ L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic ℚ L)
  haveI : Algebra.IsAlgebraic ℤ B := Algebra.IsAlgebraic.of_injective
    (B.toSubring.subtype.toIntAlgHom) (fun _ _ h => Subtype.ext h)
  by_contra h
  obtain ⟨r,hr,div⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) (x-y)).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr h))
  change x - y ∣ (r : B) at div
  cases r with
  | ofNat m =>
    change x - y ∣ ((m : ℤ) : B) at div
    rw [Int.cast_natCast] at div
    exact hr (by rw [firstCMShiftNatDivN7 B m (fun n => (hd n).trans div)]; rfl)
  | negSucc m =>
    rw [Int.cast_negSucc,dvd_neg] at div
    have hm := firstCMShiftNatDivN7 B (m+1) (fun n => (hd n).trans (by simpa using div))
    omega
#print axioms firstCMShiftValSepN7
end Q484.Crystal.NeroFirstCopy
