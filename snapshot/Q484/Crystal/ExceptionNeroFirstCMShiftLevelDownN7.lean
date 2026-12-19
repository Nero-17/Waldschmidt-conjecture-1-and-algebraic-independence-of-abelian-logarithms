import Q484.Crystal.ExceptionNeroFirstCMLevelNatPD

namespace Q484.Crystal.NeroFirstCopy

variable {L : Type} [Field L] (B : ValuationSubring L) {k m n : ℕ}

def firstCMLevelDownN7 (h : m ≤ n) :
    firstCMLevelRing B n →+* firstCMLevelRing B m :=
  Ideal.Quotient.factor (show Ideal.span ({(3 : B) ^ (n+1)} : Set B) ≤
      Ideal.span ({(3 : B) ^ (m+1)} : Set B) from
    Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (3 : B) (Nat.succ_le_succ h)))

theorem firstCMLevelDownN7_map (h : m ≤ n) (x : B) :
    firstCMLevelDownN7 B h (algebraMap B (firstCMLevelRing B n) x) =
      algebraMap B (firstCMLevelRing B m) x := rfl

theorem firstCMLevelDownN7_surjective (h : m ≤ n) :
    Function.Surjective (firstCMLevelDownN7 B h) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨algebraMap B (firstCMLevelRing B n) x, rfl⟩

theorem firstCMLevelDownN7_comp (h : k ≤ m) (g : m ≤ n) :
    (firstCMLevelDownN7 B h).comp (firstCMLevelDownN7 B g) =
      firstCMLevelDownN7 B (h.trans g) := by
  apply RingHom.ext
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rfl

end Q484.Crystal.NeroFirstCopy
