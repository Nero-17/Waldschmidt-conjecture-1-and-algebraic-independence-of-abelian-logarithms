import Q484.HeightGrid.HJet
import Q484.Readout.DirectionalJet

namespace Q484.HeightGrid
open Q484.Readout MvPolynomial
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

private theorem pascal (n : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : R) * f (i+1)) +
    (∑ i ∈ Finset.range (n+1), (n.choose i : R) * f i) =
    ∑ i ∈ Finset.range (n+2), ((n+1).choose i : R) * f i := by
  rw [Finset.sum_range_succ' (n := n+1)]
  rw [Finset.sum_range_succ (n := n),Finset.sum_range_succ' (n := n),
    Finset.sum_range_succ (n := n)]
  simp [Nat.choose_succ_succ,add_mul,Finset.sum_add_distrib,Nat.succ_eq_add_one]
  abel

theorem iter_leibniz (D : Derivation K R R) (x y : R) (n : ℕ) :
    D^[n] (x*y) = ∑ i ∈ Finset.range (n+1), (n.choose i : R) * (D^[i] x * D^[n-i] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_sum,← pascal n (fun i => D^[i] x * D^[n+1-i] y),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show n+1-i = n-i+1 by omega, Nat.add_sub_add_right,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    simp [Derivation.leibniz,smul_eq_mul]
    ring

variable {L : Type} [NormedField L] [Algebra K L]

theorem derivation_hjet (D : Derivation K R R) (ev : R →ₐ[K] L)
    (x y b : R) (g : K) (hx : D x = y) (hy : D y = 6 * (x*x) - algebraMap K R (g/2))
    (hb : D b = x) :
    HJet (fun n => ev (D^[n] x)) (fun n => ev (D^[n] y))
      (fun n => ev (D^[n] b)) (algebraMap K L g) := by
  have hsub (n : ℕ) (a c : R) : D^[n] (a-c) = D^[n] a - D^[n] c := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]
  have hmul (n : ℕ) (a : R) : D^[n] (6 * a) = 6 * D^[n] a := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      simp [Derivation.leibniz,smul_eq_mul]
  have hconst (n : ℕ) : D^[n] (algebraMap K R (g/2)) =
      if n = 0 then algebraMap K R (g/2) else 0 := by
    cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply,Derivation.map_algebraMap]
      simp [Function.iterate_fixed (map_zero D)]
  constructor
  · intro n; rw [Function.iterate_succ_apply,hx]
  · intro n
    rw [Function.iterate_succ_apply,hy,hsub,hmul,iter_leibniz,hconst]
    simp [apply_ite ev]
  · intro n; rw [Function.iterate_succ_apply,hb]

end
end Q484.HeightGrid
