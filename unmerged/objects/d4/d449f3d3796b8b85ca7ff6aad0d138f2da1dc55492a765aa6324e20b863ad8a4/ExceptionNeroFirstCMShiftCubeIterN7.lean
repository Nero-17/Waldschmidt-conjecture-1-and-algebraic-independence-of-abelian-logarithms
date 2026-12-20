import Q484.Crystal.PDNilpotent

namespace Q484.Crystal.NeroFirstCopy

theorem firstCMShiftCubeIterN7 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (ζ : R) (hz : ζ^2 + ζ + 1 = 0) (a : ℕ) (ha : (3 : A)^a = 0)
    (D : Module.End R A)
    (hc : ∀ y : A, (D^3) y ∈ Ideal.span ({algebraMap R A (ζ-1)} : Set A)) :
    D^(6*a) = 0 := by
  have step (n : ℕ) (y : A) : ∃ t : A, (D^(3*n)) y = (ζ-1)^n • t := by
    induction n generalizing y with
    | zero => exact ⟨y, by simp⟩
    | succ n ih =>
      obtain ⟨z,hz'⟩ := Ideal.mem_span_singleton.mp (hc y)
      rw [← Algebra.smul_def] at hz'
      obtain ⟨t,ht⟩ := ih z
      refine ⟨t,?_⟩
      rw [Nat.mul_succ,pow_add,Module.End.mul_apply,hz',map_smul,ht,smul_smul,pow_succ']
  have he : (ζ-1)^2 = 3 * (-ζ) := by linear_combination hz
  have hzero : algebraMap R A ((ζ-1)^(2*a)) = 0 := by
    rw [pow_mul,he,mul_pow,map_mul,map_pow,map_ofNat,ha,zero_mul]
  apply LinearMap.ext
  intro y
  change (D^(6*a)) y = 0
  obtain ⟨t,ht⟩ := step (2*a) y
  rw [show 6*a = 3*(2*a) by omega,ht,Algebra.smul_def,hzero,zero_mul]

#print axioms firstCMShiftCubeIterN7
end Q484.Crystal.NeroFirstCopy
