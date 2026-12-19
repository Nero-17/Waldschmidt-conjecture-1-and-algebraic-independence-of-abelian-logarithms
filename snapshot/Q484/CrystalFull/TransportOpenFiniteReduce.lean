import Q484.CrystalFull.TransportOpenFinitePower
namespace Q484.Crystal
open Filter
variable (O : Type*) [CommRing O] {M : Type*} [CommRing M] [Algebra O M]
  (x y : M)
set_option maxHeartbeats 800000

lemma openBound_reduce (n : ℕ) (hx : x ^ 3 ∈ openBound O x y 2)
    (hy : y ^ (n+1) ∈ openBound O x y n) (d : ℕ) :
    openBound O x y d ≤ openBound O x y (n+2) := by
  induction d with
  | zero => exact openBound_mono O x y (by omega)
  | succ d ih =>
    apply Submodule.span_le.mpr
    rintro b ⟨i,j,hij,rfl⟩
    by_cases hi : 3 ≤ i
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [pow_add,mul_assoc]
      exact ih (openBound_mono O x y (n:=2+(k+j)) (by omega)
        (openBound_mul O x y hx (openBound_monom O x y le_rfl)))
    by_cases hj : n+1 ≤ j
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [pow_add,mul_left_comm]
      exact ih (openBound_mono O x y (n:=n+(i+k)) (by omega)
        (openBound_mul O x y hy (openBound_monom O x y le_rfl)))
    exact openBound_monom O x y (by omega)

lemma openBound_cubic (a₁ a₂ a₃ a₄ a₆ : O)
    (h : x ^ 3 = y ^ 2 + algebraMap O M a₁ * x * y + algebraMap O M a₃ * y -
      algebraMap O M a₂ * x ^ 2 - algebraMap O M a₄ * x - algebraMap O M a₆) :
    x ^ 3 ∈ openBound O x y 2 := by
  have mul (r : O) (b : M) (hb : b ∈ openBound O x y 2) :
      algebraMap O M r * b ∈ openBound O x y 2 := by
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ hb
  rw [h,mul_assoc (algebraMap O M a₁)]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (openBound_Y O x y 2) (mul _ _ ?_))
    (mul _ _ ?_)) (mul _ _ ?_)) (mul _ _ ?_)) ?_
  · simpa using openBound_monom O x y (i:=1) (j:=1) (n:=2) (by omega)
  · simpa using openBound_monom O x y (i:=0) (j:=1) (n:=2) (by omega)
  · simpa using openBound_monom O x y (i:=2) (j:=0) (n:=2) (by omega)
  · simpa using openBound_monom O x y (i:=1) (j:=0) (n:=2) (by omega)
  · simpa using mul a₆ 1 (openBound_one O x y 2)

end Q484.Crystal
