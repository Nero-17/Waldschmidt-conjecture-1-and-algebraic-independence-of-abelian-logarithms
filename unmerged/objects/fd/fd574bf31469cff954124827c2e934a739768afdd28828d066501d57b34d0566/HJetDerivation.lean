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
  simp only [Nat.choose_zero,Nat.choose_self,Nat.cast_one,one_mul,Nat.choose_succ_succ,
    Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
    Nat.cast_zero,zero_mul]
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

end
end Q484.HeightGrid
