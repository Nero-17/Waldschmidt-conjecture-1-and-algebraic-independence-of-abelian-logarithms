import JPackTransportOpenDisk
namespace Q484.N22Disk
variable {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
theorem transport_pairing_open_disk {q : ℕ} (hq : 1 < q)
    (a : ℕ → Matrix (Fin 2) (Fin 2) K) (ha : a 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n → ∀ i j : Fin 2, ∃ m ≤ n/q, ∃ r s : Fin 2,
      ‖a n i j‖ ≤ (q : ℝ) * ‖a m r s‖)
    (F : K → Matrix (Fin 2) (Fin 2) K)
    {z : K} (hz : ‖z‖ < 1)
    (hF : ∀ t : K, ‖t‖ < 1 →
      (F t).transpose * !![0,1;-1,0] * F t = (q : K) • !![0,1;-1,0])
    (he : ∀ t : K, ‖t‖ < 1 → F t * matrixSeries₂ a t = matrixSeries₂ a (t ^ q) * F 0) :
    (matrixSeries₂ a z).det = 1 ∧ ((matrixSeries₂ a z)⁻¹).det = 1 ∧
    (∀ i j, Summable (fun n => ‖a n i j * z ^ n‖)) ∧
    (∀ i j, HasSum (fun n => (a n).adjugate i j * z ^ n) ((matrixSeries₂ a z)⁻¹ i j)) ∧
    (∀ n : ℕ, 0 < n → ∀ i j, ‖(a n).adjugate i j‖ ≤ (q : ℝ) * n) := by
  refine transport_open_disk hq a ha hrec F hz ?_ (by exact_mod_cast (show q ≠ 0 by omega)) he
  intro t ht
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) K => A 0 1) (hF t ht)
  simp [Matrix.mul_apply,Fin.sum_univ_two] at h
  linear_combination h

end Q484.N22Disk
