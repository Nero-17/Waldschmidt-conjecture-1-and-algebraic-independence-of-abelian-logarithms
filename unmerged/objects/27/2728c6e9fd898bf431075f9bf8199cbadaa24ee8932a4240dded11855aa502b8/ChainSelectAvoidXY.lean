import Q484.HeightComplex.RankAvoidXY
import Q484.HeightComplex.RankMultipleFree
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height Filter
open scoped Classical
variable {I : Type} [Fintype I] {G : Type*} [AddCommGroup G] {K : Type} [Field K] [CharZero K]
  {g₂ g₃ : K} (P : I → G) (ind : LinearIndependent ℤ P)
  (f : G →+ (markedShort g₂ g₃).Point) (inj : Function.Injective f)
include ind inj in
theorem chainSelectAvoidXYEventually :
    ∀ᶠ n : ℕ in atTop, LinearIndependent ℤ (fun i => n • P i) ∧
      LinearIndependent ℤ (fun i => f (n • P i)) ∧
      ∀ i, markedX (f (n • P i)) ≠ 0 ∧ markedY (f (n • P i)) ≠ 0 := by
  have free : LinearIndependent ℤ (fun i => f (P i)) := by
    simpa only [one_smul] using rankMultipleImageFree ind 1 Nat.one_pos f inj
  filter_upwards [rankAvoidXY _ free,eventually_gt_atTop 0] with n h hn
  refine ⟨rankMultipleFree ind n hn,rankMultipleImageFree ind n hn f inj,?_⟩
  simpa only [map_nsmul] using h

include ind inj in
theorem chainSelectAvoidXY (k : ℕ) (hk : 0 < k) :
    ∃ m : ℕ, 2 ≤ m ∧ k ∣ m ∧ ∀ n : ℕ, 0 < n → m ∣ n →
      LinearIndependent ℤ (fun i => n • P i) ∧
      LinearIndependent ℤ (fun i => f (n • P i)) ∧
      ∀ i, markedX (f (n • P i)) ≠ 0 ∧ markedY (f (n • P i)) ≠ 0 := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (chainSelectAvoidXYEventually P ind f inj)
  have h : a + 2 ≤ k * (a + 2) := Nat.le_mul_of_pos_left _ hk
  refine ⟨k * (a+2),by omega,dvd_mul_right _ _,?_⟩
  intro n hn hd
  exact ha n (le_trans (by omega : a ≤ k * (a+2)) (Nat.le_of_dvd hn hd))

#print axioms chainSelectAvoidXY
end Q484.JointCrystal
