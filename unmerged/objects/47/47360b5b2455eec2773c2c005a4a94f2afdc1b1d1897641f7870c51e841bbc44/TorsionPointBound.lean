import Q484.HeightFull.HValueTorsionGroup
namespace Q484.Height
variable {K L G : Type} [NormedField K] [CharZero K] [NormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L] [AddCommGroup G]

theorem torsionPointBound (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (x b : G → K) (N : ℕ) (hn : 0 < N) (hp : ¬ p ∣ N)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (x P)‖ ≤ (p:ℝ)^2)
    (neg : ∀ P, N • P = 0 → P ≠ 0 → b (-P) = -b P)
    (sq : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
      (b P + b Q - b (P+Q))^2 = x P + x Q + x (P+Q))
    (P : G) (ht : N • P = 0) (nz : P ≠ 0) : ‖g (b P)‖ ≤ (p:ℝ) := by
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht
  have ho := Nat.pos_of_dvd_of_pos hd hn
  have hne : addOrderOf P ≠ 1 := by
    intro e
    have h : (1:ℕ) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq e)
    exact nz (by simpa using h)
  let n := addOrderOf P - 2
  have hn' : n + 2 = addOrderOf P := by unfold n; omega
  have hnz (k : ℕ) (hk : k ≤ n) : (k+1) • P ≠ 0 := by
    intro h
    have e := Nat.le_of_dvd (by omega : 0 < k+1) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    omega
  have ht' (k : ℕ) : N • ((k+1) • P) = 0 := by rw [smul_comm,ht,smul_zero]
  let a : ℕ → Fin (n+1) := fun k => ⟨min k n,by omega⟩
  let u := fun j : Fin (n+1) => (j.val+1) • P
  have e (k : ℕ) (hk : k ≤ n) : u (a k) = (k+1) • P := by
    simp only [u,a,min_eq_left hk]
  have ez : u (a 0) = P := by rw [e 0 (by omega),one_nsmul]
  have en : u (a n) = -P := by
    rw [e n le_rfl,eq_neg_iff_add_eq_zero,← succ_nsmul,hn']
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  have hb := torsion_b_bound p g (fun j => x (u j)) (fun j => b (u j))
    (fun j => hx _ (ht' _) (hnz _ (by omega))) (a 0) n
    (fun h => hp (dvd_trans h (hn' ▸ hd : n+2 ∣ N))) a rfl
    (by rw [ez,en]; exact neg P ht nz) (by
      intro k hk
      rw [ez,e k (by omega),e (k+1) (by omega),succ_nsmul P (k+1)]
      exact sq _ _ (ht' k) ht (hnz k (by omega)) nz (by
        rw [← succ_nsmul]; exact hnz (k+1) (by omega)))
  rwa [ez] at hb
#print axioms torsionPointBound
end Q484.Height
