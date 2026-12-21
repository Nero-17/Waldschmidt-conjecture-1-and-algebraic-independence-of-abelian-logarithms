import JYTowerOrbit

namespace Q484.HeightGrid
open scoped Classical

variable {G : Type} [AddCommGroup G] {P : G} {N t : ℕ}

theorem towerProjectionInjective (base : G) (a : ℕ)
    (hP : addOrderOf P = N) (ht : t ≤ N) :
    Function.Injective (fun i : Fin t => base + (a + i.val) • P) := by
  have aux : ∀ i j : Fin t, i.val ≤ j.val →
      i.val • P = j.val • P → i.val = j.val := by
    intro i j hij he
    have hz : (j.val - i.val) • P = 0 := by
      have hh : i.val • P + (j.val - i.val) • P = i.val • P + 0 := by
        rw [← add_nsmul, Nat.add_sub_of_le hij, add_zero, he]
      exact add_left_cancel hh
    have hd : N ∣ j.val - i.val := by
      rw [← hP]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    have hj : j.val < N := lt_of_lt_of_le j.isLt ht
    by_contra hne
    have hpos : 0 < j.val - i.val := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  intro i j he
  change base + (a + i.val) • P = base + (a + j.val) • P at he
  rw [add_nsmul, add_nsmul] at he
  have h : i.val • P = j.val • P := add_left_cancel (add_left_cancel he)
  apply Fin.ext
  rcases le_total i.val j.val with hij | hji
  · exact aux i j hij h
  · exact (aux j i hji h.symm).symm

theorem towerProjectionTorsion (base : G) (a : ℕ)
    (hP : addOrderOf P = N) (i j : Fin t) :
    N • ((base + (a + i.val) • P) - (base + (a + j.val) • P)) = 0 := by
  have hz : N • P = 0 := by
    rw [← hP]
    exact addOrderOf_nsmul_eq_zero P
  rw [smul_sub, smul_add, smul_add, smul_comm N (a + i.val) P,
    smul_comm N (a + j.val) P, hz, smul_zero, smul_zero, sub_self]

theorem towerProjectionFiniteRows (base : G) (a : ℕ)
    (hP : addOrderOf P = N) (ht : t ≤ N)
    (H : AddSubgroup G) (hfree : ∀ z ∈ H, N • z = 0 → z = 0) (x : G) :
    (Finset.univ.filter (fun i : Fin t => base + (a + i.val) • P - x ∈ H)).card ≤ 1 :=
  towerFiniteOrbitRows (fun i : Fin t => base + (a + i.val) • P)
    (towerProjectionInjective base a hP ht) N
    (towerProjectionTorsion base a hP) H hfree x

theorem towerProjectionFormalRows {K : Type} [NormedField K]
    (base : G) (a : ℕ) (hP : addOrderOf P = N) (hend : a + t ≤ N)
    (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    (x : G) :
    (Finset.univ.filter (fun i : Fin t => base + (a + i.val) • P - x ∈ H)).card ≤ 1 :=
  towerProjectionFiniteRows base a hP (show t ≤ N by omega) H
    (towerFormalNoTorsion N H coord zero ball expansion) x

theorem towerProjectionBlockEnd (N size : ℕ) (j : Fin (N / size)) :
    j.val * size + towerBlockLength N size j ≤ N := by
  have hu := Nat.mul_le_mul_right size (show j.val + 1 ≤ N / size from j.isLt)
  have hd := Nat.div_add_mod N size
  rw [Nat.mul_comm size (N / size)] at hd
  unfold towerBlockLength
  split
  · rename_i h
    rw [← h, Nat.add_mul, one_mul] at hd
    omega
  · rw [Nat.add_mul, one_mul] at hu
    omega

theorem towerProjectionMergedRows {K : Type} [NormedField K]
    (base : G) (hP : addOrderOf P = N) (r : ℝ)
    (j : Fin (N / ⌈r ^ 60⌉₊)) (H : AddSubgroup G) (coord : G → K)
    (zero : ∀ z ∈ H, coord z = 0 → z = 0)
    (ball : ∀ z ∈ H, ‖coord z‖ < ‖(N : K)‖)
    (expansion : ∀ z ∈ H, N • z = 0 → ‖(N : K) * coord z‖ ≤ ‖coord z‖ ^ 2)
    (x : G) :
    (Finset.univ.filter (fun i : Fin (towerBlockLength N ⌈r ^ 60⌉₊ j) =>
      base + (towerBlockIndex N ⌈r ^ 60⌉₊ ⟨j,i⟩).val • P - x ∈ H)).card ≤ 1 :=
  towerProjectionFormalRows base (j.val * ⌈r ^ 60⌉₊) hP
    (towerProjectionBlockEnd N ⌈r ^ 60⌉₊ j) H coord zero ball expansion x

end Q484.HeightGrid
