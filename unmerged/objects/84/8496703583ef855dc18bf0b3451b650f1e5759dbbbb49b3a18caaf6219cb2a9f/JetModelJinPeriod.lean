import Q484.CrystalFull.JetModelJinWard
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)
variable (x y : k)

theorem jetModelWardNext (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (t : ℕ) (ht : 3 ≤ t)
    (z : jetModelWard D x y t = 0)
    (prior : ∀ i : ℕ, 0 < i → i < t → jetModelWard D x y i ≠ 0) :
    jetModelWard D x y ((t:ℤ)+1) ≠ 0 := by
  by_cases e : t = 3
  · subst t
    norm_num [jetModelWard] at z ⊢
    have a := jetModelFourthIdentity D x y h
    dsimp only at a
    rw [a,z]
    simpa using And.intro d d
  have a := jetModelWardRec D x y ((t:ℤ)-1) 2
  dsimp only at a
  rw [show (t:ℤ)-1+2 = t+1 by ring,sub_add_cancel,z,zero_mul,zero_mul,zero_sub] at a
  have b := prior 3 (by decide) (by omega)
  have c := prior (t-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at c
  norm_num only [Nat.cast_ofNat] at b
  rw [show (2:ℤ)+1 = 3 by decide,show (2:ℤ)-1 = 1 by decide,
    show jetModelWard D x y 1 = 1 by simp [jetModelWard],mul_one] at a
  exact left_ne_zero_of_mul (a.symm ▸ neg_ne_zero.mpr (mul_ne_zero b (pow_ne_zero 2 c)) :
    jetModelWard D x y ((t:ℤ)+1)*jetModelWard D x y ((t:ℤ)-1-2) ≠ 0)

theorem jetModelWardPeriod (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (t : ℕ) (ht : 3 ≤ t)
    (z : jetModelWard D x y t = 0)
    (prior : ∀ i : ℕ, 0 < i → i < t → jetModelWard D x y i ≠ 0) (n : ℕ) :
    jetModelWard D x y n = 0 ↔ t ∣ n := by
  refine ⟨?_,fun hn => zero_dvd_iff.mp ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro zn
      by_cases hn : n < t
      · by_cases en : n = 0
        · simp [en]
        exact (prior n (by omega) hn zn).elim
      have a := jetModelWardRec D x y ((n:ℤ)-t) t
      dsimp only at a
      rw [sub_add_cancel,zn,zero_mul,z,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub] at a
      have c := prior (t-1) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one] at c
      have q := (mul_eq_zero.mp (neg_eq_zero.mp a.symm)).resolve_left
        (mul_ne_zero (jetModelWardNext D x y h d t ht z prior) c)
      have b := ih (n-t) (by omega) (by rw [Nat.cast_sub (by omega : t ≤ n)]; exact
        (sq_eq_zero_iff.mp q))
      exact (Nat.sub_add_cancel (by omega : t ≤ n)) ▸ dvd_add b (dvd_refl t)
  · rw [← z]
    exact IsDvdSequence.normEDS _ _ _ t n (by exact_mod_cast hn : (t:ℤ) ∣ (n:ℤ))
end Q484.CrystalFull
