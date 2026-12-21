import Mathlib
namespace Q484.Crystal
open Filter
variable (O : Type*) [CommRing O] {M : Type*} [CommRing M] [Algebra O M]
  (x y : M)
set_option maxHeartbeats 800000

def openBound (n : ℕ) : Submodule O M :=
  Submodule.span O {z | ∃ i j : ℕ, i + j ≤ n ∧ z = x ^ i * y ^ j}

lemma openBound_mono {n m : ℕ} (h : n ≤ m) : openBound O x y n ≤ openBound O x y m := by
  apply Submodule.span_mono
  rintro z ⟨i,j,hd,rfl⟩
  exact ⟨i,j,hd.trans h,rfl⟩

lemma openBound_monom {n i j : ℕ} (h : i + j ≤ n) :
    x ^ i * y ^ j ∈ openBound O x y n :=
  Submodule.subset_span ⟨i,j,h,rfl⟩

lemma openBound_one (n : ℕ) : (1 : M) ∈ openBound O x y n := by
  simpa using openBound_monom O x y (n:=n) (i:=0) (j:=0) (by omega)

lemma openBound_mul {a b : M} {n m : ℕ} (ha : a ∈ openBound O x y n)
    (hb : b ∈ openBound O x y m) : a*b ∈ openBound O x y (n+m) := by
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨i,j,hij,rfl⟩ := h
    induction hb using Submodule.span_induction with
    | mem b h =>
      obtain ⟨k,l,hkl,rfl⟩ := h
      rw [mul_mul_mul_comm,← pow_add,← pow_add]
      exact openBound_monom O x y (by omega)
    | zero => simp
    | add a b _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
    | smul r a _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  | zero => simp
  | add a b _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul r a _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

lemma openBound_fg (n : ℕ) : (openBound O x y n).FG := by
  apply Submodule.fg_span
  refine (((Set.finite_Iic n).prod (Set.finite_Iic n)).image
    (fun ij : ℕ × ℕ => x ^ ij.1 * y ^ ij.2)).subset ?_
  rintro z ⟨i,j,h,rfl⟩
  exact ⟨(i,j),⟨show i ≤ n by omega,show j ≤ n by omega⟩,rfl⟩

end Q484.Crystal
