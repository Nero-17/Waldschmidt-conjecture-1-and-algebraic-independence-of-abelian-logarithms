import Q484.Crystal.ExceptionNeroFirstCMLevelNatPD

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy

variable {L : Type} [Field L] (B : ValuationSubring L) [CharP (ResidueField B) 3] (n : ℕ)

noncomputable def firstCMLevelRed : firstCMLevelRing B n →+* ResidueField B :=
  Ideal.Quotient.lift _ (residue B) (by
    change Ideal.span ({(3:B)^(n+1)} : Set B) ≤ RingHom.ker (residue B)
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_ofNat]
    rw [show (3 : ResidueField B) = 0 by simpa using CharP.cast_eq_zero (ResidueField B) 3,
      zero_pow (Nat.succ_ne_zero n)])

@[simp] theorem firstCMLevelRed_map (x : B) :
    firstCMLevelRed B n (algebraMap B (firstCMLevelRing B n) x) = residue B x := rfl

theorem firstCMLevelRed_surjective : Function.Surjective (firstCMLevelRed B n) := by
  intro y
  obtain ⟨x, hx⟩ := (show Function.Surjective (residue B) from residue_surjective) y
  exact ⟨algebraMap B (firstCMLevelRing B n) x, (firstCMLevelRed_map B n x).trans hx⟩

#print axioms firstCMLevelRed_map
#print axioms firstCMLevelRed_surjective
end Q484.Crystal.NeroFirstCopy
