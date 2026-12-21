import JActualHeightMarkedTorus
import JActualHeightMarkedLeading
namespace Q484.Height
set_option maxHeartbeats 3000000

theorem actualMarkedSplitBranch {K : Type*} [NormedField K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {G : Type*} [AddCommGroup G] (q : G →+ K) (t s d param : G → K)
    (σ logA logB : K → K) (agree : ∀ x, ‖x‖ = 1 → logA x = logB x)
    (x y : G) (hs : s y ≠ 0)
    (lead : ∀ z ∈ ({x,y,x+y} : Set G), param z ≠ 0 ∧
      ‖q z - param z‖ < ‖param z‖ ∧ ‖σ (q z) - q z‖ < ‖q z‖ ∧
      ∃ u : K, ‖u‖ = 1 ∧ d z = param z * u) :
    let Y := s y * (d (x+y) / (d x * d y))
    let split := σ (q x) * σ (q y) / (s y * σ (q x + q y))
    ‖Y * split‖ = 1 ∧
      logA (Y * split) + t x * q y =
        logB (d (x+y) * σ (q x) * σ (q y) / (d x * d y * σ (q x + q y))) + t x * q y := by
  classical
  intro Y split
  have h (z : G) (hz : z ∈ ({x,y,x+y} : Set G)) : ‖σ (q z)‖ = ‖d z‖ ∧ ‖q z‖ = ‖param z‖ ∧ d z ≠ 0 ∧ σ (q z) ≠ 0 := by
    obtain ⟨h0,h1,h2,h3⟩ := lead z hz
    exact actualMarkedLeading ultra (param z) (q z) (d z) (σ (q z)) h0 h1 h2 h3
  have hi := h x (by simp)
  have hj := h y (by simp)
  have hij := h (x+y) (by simp)
  have v : ‖σ (q x + q y)‖ = ‖d (x+y)‖ := by rw [← map_add]; exact hij.1
  have tor := actualMarkedTorus logA σ q t s d (fun i j => d (i+j)) x y hs
    hi.2.2.1 hj.2.2.1 hij.2.2.1 hi.1 hj.1 v
  refine ⟨tor.2.1,tor.2.2.2.trans ?_⟩
  exact actualMarkedBranch d q σ logA logB agree x y (t x) (map_add q x y)
    hi.1.symm hj.1.symm hij.1.symm hi.2.2.1 hj.2.2.1
    (by rw [← map_add]; exact hij.2.2.2)
end Q484.Height
