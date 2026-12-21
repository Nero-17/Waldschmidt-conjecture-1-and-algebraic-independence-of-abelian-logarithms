import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

variable {A : Type*} [AddCommGroup A]

theorem cm_kummer_shift {n : ℕ} (σ : A →+ A)
    (fixed : ∀ t : A, n • t = 0 → σ t = t)
    {x y : A} (same : n • x = n • y) :
    σ x - x = σ y - y := by
  have h := fixed (x - y) (by rw [smul_sub, same, sub_self])
  rw [map_sub] at h
  calc
    σ x - x = (σ x - σ y) + (σ y - x) := by abel
    _ = σ y - y := by rw [h]; abel

theorem cm_kummer_shift_family {I : Type*} (n : I → ℕ) (σ : A →+ A)
    (fixed : ∀ i (t : A), n i • t = 0 → σ t = t)
    {x y : I → A} (same : ∀ i, n i • x i = n i • y i) :
    (fun i => σ (x i) - x i) = (fun i => σ (y i) - y i) := by
  funext i
  exact cm_kummer_shift σ (fixed i) (same i)

end Q484.JointCrystal
