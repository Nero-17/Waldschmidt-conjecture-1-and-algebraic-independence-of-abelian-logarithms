import Q484.JointCrystal.ManyArithmeticPolynomial
import Q484.JointCrystal.Selection

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Readout MvPolynomial
variable {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
set_option maxHeartbeats 1000000 in
theorem manyAtWindow {h D : ℕ} (p : MvPolynomial (Empty ⊕ Slots σ) ℚ)
    (F : Frame ℂ) (B : σ → Frame K) (hb : ∀ s, (B s).det = 1)
    (a : ManyNode σ D) (W : Submodule ℂ (Words σ h → ℂ))
    (Φ : (Words σ h → ℂ) →L[ℂ] ℂ)
    (read : ∀ i : ManyNode σ D, Φ (manyGridVector h F i) = F.det ^ h * manyGridValue p i)
    (m : ℕ) (t e : ℝ) (ht : 0 ≤ t) (rate : 6*t+3+((m^4 : ℕ) : ℝ) ≤ e)
    (op : ‖Φ‖ ≤ Real.exp t) (vec : ‖manyGridVector h F a‖ ≤ Real.exp t)
    (values : ∀ i : ManyNode σ D, ‖manyGridValue p i‖ ≤ Real.exp t)
    (lower : Real.exp (-t) ≤ ‖F.det ^ h * manyGridValue p a‖)
    (anchor : Real.exp (-t) ≤ ‖manyGridValue p a‖)
    (approx : ∀ i : ManyNode σ D, ∃ z ∈ W, ‖manyGridVector h F i - z‖ ≤ Real.exp (-e))
    (input : Arithmetic W Φ (manyPhysicalJet h F (manyGridValue p) a) m
      (manyReceivingJet h B a (aeval (manyEntries Empty.elim B) p)
        (manyGridValueOver K p a) = pureCoordinates (2*h) (manyDirection σ K))) :
    aeval (manyEntries Empty.elim B) p ≠ 0 := by
  let Z := manyGridVector (σ:=σ) (D:=D) h F
  let d := fun _ : ManyNode σ D => (1:ℂ)
  let radius := fun _ : ManyNode σ D => Real.exp (-e)
  choose Y hY hD using approx
  have he : 2*t+1 ≤ e := by
    have hm : (0:ℝ) ≤ ((m^4 : ℕ) : ℝ) := by positivity
    linarith only [ht,rate,hm]
  have bounds := frame_bounds_of_exp Φ d (manyGridValue p) Z a radius
    t e ht he op vec (fun _ => by simpa [d] using Real.one_le_exp ht) values
    (by unfold Z; rw [read]; exact lower) anchor (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl)
  have budget := hyperplane_budget Φ d (manyGridValue p) Z Y a radius
    ((2:ℝ)^(m^4))⁻¹ hD bounds.1
    (fun i => (bounds.2 i).trans (frame_exp_precision t e m rate))
  have ha := norm_pos_iff.mp ((Real.exp_pos _).trans_le anchor)
  apply Q484.Criterion.nonvanishing _ W Φ d (manyGridValue p) Z Y a _ _ ha read hY budget.1 budget.2
  intro hz
  exact (manyPolynomialTrace h F B p a hb ha W Φ m input hz).exclude hz

end Q484.JointCrystal

