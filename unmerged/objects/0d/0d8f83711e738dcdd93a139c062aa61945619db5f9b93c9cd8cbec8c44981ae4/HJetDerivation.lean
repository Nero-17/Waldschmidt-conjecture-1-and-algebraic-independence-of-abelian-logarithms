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
      simpa only [nsmul_eq_mul,Nat.cast_ofNat] using map_nsmul D 6 (D^[n] a)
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
    simp [apply_ite ev, map_ofNat]
  · intro n; rw [Function.iterate_succ_apply,hb]

variable {I : Type} [Fintype I] {d : ℕ}

def hjetField (W : Fin d → I → MvPolynomial I K) (i : Fin d) :
    Derivation K (MvPolynomial I K) (MvPolynomial I K) :=
  ∑ j, W i j • pderiv j

theorem hjetField_apply (W : Fin d → I → MvPolynomial I K) (i : Fin d)
    (p : MvPolynomial I K) :
    hjetField W i p = ∑ j, W i j * pderiv j p := by
  simp [hjetField,smul_eq_mul]

theorem hjetField_X (W : Fin d → I → MvPolynomial I K) (i : Fin d) (j : I) :
    hjetField W i (X j) = W i j := by
  classical
  rw [hjetField_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [pderiv_X,Ne.symm hk]
  · simp

theorem hjetWord (W : Fin d → I → MvPolynomial I K) (i : Fin d)
    (p : MvPolynomial I K) (n : ℕ) :
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) (fun _ : Fin n => i) p =
      (hjetField W i)^[n] p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [wordDeriv,Function.iterate_succ_apply,hjetField_apply]
    exact ih _

def physicalJet (W : Fin d → I → MvPolynomial I K) (i : Fin d) (a : I → L)
    (j : I) (n : ℕ) := aeval a (wordDeriv (fun i p => ∑ k, W i k * pderiv k p)
      (fun _ : Fin n => i) (X j))

theorem physicalJet_zero (W : Fin d → I → MvPolynomial I K) (i : Fin d) (a : I → L)
    (j : I) : physicalJet W i a j 0 = a j := by simp [physicalJet,wordDeriv]

theorem physical_hjet (W : Fin d → I → MvPolynomial I K) (i : Fin d) (a : I → L)
    (x y b : I) (g : K) (hx : W i x = X y)
    (hy : W i y = 6 * (X x * X x) - C (g/2)) (hb : W i b = X x) :
    HJet (physicalJet W i a x) (physicalJet W i a y) (physicalJet W i a b) (algebraMap K L g) := by
  have he (j : I) : physicalJet W i a j =
      fun n => aeval a ((hjetField W i)^[n] (X j)) := by
    funext n
    rw [physicalJet,hjetWord]
  rw [he,he,he]
  exact derivation_hjet (hjetField W i) (aeval a) (X x) (X y) (X b) g
    ((hjetField_X _ _ _).trans hx) ((hjetField_X _ _ _).trans hy)
    ((hjetField_X _ _ _).trans hb)

end
end Q484.HeightGrid
