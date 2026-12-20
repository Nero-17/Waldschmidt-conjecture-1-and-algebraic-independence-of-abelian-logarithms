import Mathlib

namespace Q484.Crystal

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Ordered products of n independent choices in P, followed by one choice in T. -/
def exceptionFourWords (P T : Set R) : ℕ → Set R
  | 0 => T
  | n + 1 => Set.image2 (· * ·) P (exceptionFourWords P T n)

theorem exceptionFourSpanMul (K : Type*) [Field K] [Algebra K R]
    {P T : Set R} {u v : R} (hu : u ∈ Submodule.span K P)
    (hv : v ∈ Submodule.span K T) :
    u*v ∈ Submodule.span K (Set.image2 (· * ·) P T) := by
  induction hu using Submodule.span_induction with
  | mem a ha =>
    induction hv using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
    | zero => simp
    | add b c _ _ hb hc => rw [mul_add]; exact Submodule.add_mem _ hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem exceptionFourExtend (x y : R) (P T : Set R) (d s : ℕ)
    (hp : ∀ a b : ℕ, a+b=d → x^a*y^b ∈ Submodule.span K P)
    (ht : ∀ a b : ℕ, a+b=s → x^a*y^b ∈ Submodule.span K T)
    (r a b : ℕ) (h : a+b=d*r+s) :
    x^a*y^b ∈ Submodule.span K (exceptionFourWords P T r) := by
  induction r generalizing a b with
  | zero => exact ht a b (by simpa using h)
  | succ r ih =>
    rw [Nat.mul_succ] at h
    let i := min a d
    let j := d-i
    have hi : i ≤ a := min_le_left _ _
    have hij : i+j=d := by unfold j i; omega
    have hj : j ≤ b := by unfold j i; omega
    have hs : a-i+(b-j)=d*r+s := by omega
    have eq : x^i*y^j * (x^(a-i)*y^(b-j)) = x^a*y^b := by
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.add_sub_of_le hi,
        Nat.add_sub_of_le hj]
    rw [← eq, exceptionFourWords]
    exact exceptionFourSpanMul K (hp i j hij) (ih _ _ hs)

theorem exceptionFourEvenSpan (x y : R) (P Q : Set R)
    (hp : ∀ a b : ℕ, a+b=4 → x^a*y^b ∈ Submodule.span K P)
    (hq : ∀ a b : ℕ, a+b=2 → x^a*y^b ∈ Submodule.span K Q)
    (r e a b : ℕ) (h : a+b=4*r+2*e) :
    x^a*y^b ∈ Submodule.span K
      (exceptionFourWords P (exceptionFourWords Q {1} e) r) := by
  apply exceptionFourExtend x y P _ 4 (2*e) hp _ r a b h
  intro i j hij
  apply exceptionFourExtend x y Q {1} 2 0 hq _ e i j (by omega)
  intro c d hcd
  have hc : c = 0 := by omega
  have hd : d = 0 := by omega
  rw [hc,hd,pow_zero,pow_zero,one_mul]
  exact Submodule.subset_span (Set.mem_singleton _)

theorem exceptionFourEvenHomogeneous (x y : R) (P Q : Set R)
    (hp : ∀ a b : ℕ, a+b=4 → x^a*y^b ∈ Submodule.span K P)
    (hq : ∀ a b : ℕ, a+b=2 → x^a*y^b ∈ Submodule.span K Q)
    (n : ℕ) (hn : Even n) :
    Submodule.span K {z : R | ∃ a b : ℕ, a+b=n ∧ x^a*y^b=z} ≤
      Submodule.span K (exceptionFourWords P (exceptionFourWords Q {1} (n%4/2)) (n/4)) := by
  apply Submodule.span_le.mpr
  rintro z ⟨a,b,hab,rfl⟩
  obtain ⟨m,hm⟩ := hn
  exact exceptionFourEvenSpan x y P Q hp hq _ _ _ _ (by omega)

#print axioms exceptionFourEvenSpan
#print axioms exceptionFourEvenHomogeneous
end Q484.Crystal
