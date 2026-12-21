import JZCMIdentify
import JZCMExp

namespace Q484.JointCrystal
variable {K A : Type*} [NormedField K] [CommRing A] [Algebra K A]

def cmGeometricLog (D : Derivation K A A) (v : A →ₐ[K] K) (X b : A) : ℕ → K
  | 0 => 0
  | 1 => -(v b)
  | n+2 => -(v ((D.toLinearMap ^ n) X) / ((n+2).factorial : K))

theorem cmGeometricLog_eq (D : Derivation K A A) (v : A →ₐ[K] K)
    (X Y b : A) (g : K) (hX : D X = Y)
    (hY : D Y = 6 * X^2 - algebraMap K A (g/2)) (hb : D b = X) :
    cmGeometricLog D v X b = cmHpLog (v X) (v Y) (v b) g := by
  funext n
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    rw [cmGeometricLog, cmHpLog, cmJet_actual_X D v X Y b g hX hY hb n]

theorem cmGeometricLog_disk [CharZero K] [CompleteSpace K]
    (hu : ∀ u v : K, ‖u+v‖ ≤ max ‖u‖ ‖v‖)
    (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P^n)
    (D : Derivation K A A) (X Y b : A) (g : K)
    (hX : D X = Y) (hY : D Y = 6 * X^2 - algebraMap K A (g/2)) (hb : D b = X)
    (hg : ‖g/2‖ ≤ M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (v : A →ₐ[K] K) (q : K),
      ‖v X‖ ≤ M → ‖v Y‖ ≤ M → ‖v b‖ ≤ M → ‖q‖ < r →
      Summable (fun n => cmGeometricLog D v X b n * q^n) ∧
      ∀ ε : K, ‖ε‖ ≤ 1 →
        Summable (fun n : ℕ =>
          (ε * (∑' j, cmGeometricLog D v X b j * q^j))^n / (n.factorial : K)) := by
  obtain ⟨r,hr,h⟩ := cmHpLog_exp_disk hu M P hM hP hf
  refine ⟨r,hr,?_⟩
  intro v q hx hy hv hq
  rw [cmGeometricLog_eq D v X Y b g hX hY hb]
  exact h (v X) (v Y) (v b) g q hx hy hv hg hq
end Q484.JointCrystal
