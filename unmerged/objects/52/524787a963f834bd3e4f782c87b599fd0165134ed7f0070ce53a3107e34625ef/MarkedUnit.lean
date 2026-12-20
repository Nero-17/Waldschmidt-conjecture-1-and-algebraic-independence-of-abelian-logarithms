import Q484.Height.Grid
open scoped NumberField
namespace Q484.Height

variable {G K I : Type*} [AddCommGroup G] [Field K]
open Real

theorem marked_unit_bound (f : G → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ x y, |f (x + y) - f x - f y| ≤ C)
    (Y Y₀ : G) {N a : ℕ} (hn : 0 < N) (ha : a ≤ N)
    (eq : N • Y = a • Y₀) : |f Y| ≤ |f Y₀| + 2 * C := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases a with
  | succ a => exact grid_torus_bound f hc hf Y Y₀ (Nat.le_of_succ_le_succ ha) eq
  | zero =>
    rw [zero_smul] at eq
    have h := grid_add_error f hc hf Y n
    rw [eq] at h
    have hz := hf 0 0
    rw [zero_add,sub_self,zero_sub,abs_neg] at hz
    have hp : 0 < (n : ℝ)+1 := by positivity
    have H := abs_le.mp h
    have H₀ := abs_le.mp hz
    have hf' : |f Y| ≤ C := by
      apply abs_le.mpr
      constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith
    linarith [abs_nonneg (f Y₀)]

namespace MarkedUnit

noncomputable def modulus (v : AbsoluteValue K ℝ) (u : Kˣ) : ℝ := log (v (u : K))

theorem modulus_mul (v : AbsoluteValue K ℝ) (x y : Kˣ) :
    modulus v (x*y) = modulus v x + modulus v y := by
  unfold modulus
  rw [Units.val_mul,map_mul,Real.log_mul (v.pos x.ne_zero).ne' (v.pos y.ne_zero).ne']

theorem modulus_abs (v : AbsoluteValue K ℝ) (x : Kˣ) {C : ℝ}
    (hi : v (x : K) ≤ exp C) (lo : v (↑x⁻¹ : K) ≤ exp C) :
    |modulus v x| ≤ C := by
  have hu := (Real.log_le_iff_le_exp (v.pos x.ne_zero)).mpr hi
  have hl := (Real.log_le_iff_le_exp (v.pos x⁻¹.ne_zero)).mpr lo
  have he := modulus_mul v x x⁻¹
  rw [mul_inv_cancel] at he
  have hz : modulus v 1 = 0 := by simp [modulus]
  rw [hz] at he
  unfold modulus at he ⊢
  exact abs_le.mpr ⟨by linarith,hu⟩

variable [Fintype I]

noncomputable def cost (C : I × I × I → ℝ) : ℝ := ∑ i, max 0 (C i)

theorem cost_nonneg (C : I × I × I → ℝ) : 0 ≤ cost C :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem cost_le (C : I × I × I → ℝ) (i : I × I × I) : C i ≤ cost C :=
  (le_max_right _ _).trans (Finset.single_le_sum
    (f := fun i => max 0 (C i)) (fun _ _ => le_max_left _ _) (Finset.mem_univ i))

theorem selected (v : AbsoluteValue K ℝ) (chart : G → I) (t : I → G → Kˣ)
    (factor : I → I → I → G → G → Kˣ) (C : I × I × I → ℝ)
    (law : ∀ x y, t (chart (x+y)) (x+y) =
      t (chart x) x * t (chart y) y * factor (chart x) (chart y) (chart (x+y)) x y)
    (bounds : ∀ x y, let e := factor (chart x) (chart y) (chart (x+y)) x y
                     let c := C (chart x,chart y,chart (x+y))
                     v (e : K) ≤ exp c ∧ v (↑e⁻¹ : K) ≤ exp c)
    (Y Y₀ : G) {N a : ℕ} (hn : 0 < N) (ha : a ≤ N) (eq : N • Y = a • Y₀) :
    |modulus v (t (chart Y) Y)| ≤ |modulus v (t (chart Y₀) Y₀)| + 2 * cost C := by
  refine marked_unit_bound (fun x => modulus v (t (chart x) x)) (cost_nonneg C)
    ?_ Y Y₀ hn ha eq
  intro x y
  rw [law,modulus_mul,modulus_mul,show ∀ a b c : ℝ, a+b+c-a-b=c by intros; ring]
  exact (modulus_abs v _ (bounds x y).1 (bounds x y).2).trans (cost_le C _)

open Filter

theorem cost_cofinite {V : Type*} (v : V → AbsoluteValue K ℝ)
    (chart : V → G → I) (t : I → G → Kˣ) (C : V → I × I × I → ℝ) (Y₀ : G)
    (hc : ∀ i, ∀ᶠ w in cofinite, C w i = 0)
    (ht : ∀ i, ∀ᶠ w in cofinite, v w (t i Y₀ : K) = 1) :
    ∀ᶠ w in cofinite, |modulus (v w) (t (chart w Y₀) Y₀)| + 2 * cost (C w) = 0 := by
  filter_upwards [eventually_all.mpr hc, eventually_all.mpr ht] with w hw hu
  simp [modulus,hu,cost,hw]

theorem coordinate_bounds (v : AbsoluteValue K ℝ) (u : Kˣ) {B : ℝ}
    (h : |modulus v u| ≤ B) :
    v (u : K) ≤ exp B ∧ v (↑u⁻¹ : K) ≤ exp B := by
  have he := modulus_mul v u u⁻¹
  rw [mul_inv_cancel,show modulus v 1 = 0 by simp [modulus]] at he
  constructor
  · exact (Real.log_le_iff_le_exp (v.pos u.ne_zero)).mp (abs_le.mp h).2
  · apply (Real.log_le_iff_le_exp (v.pos (u⁻¹).ne_zero)).mp
    change modulus v u⁻¹ ≤ B
    linarith [(abs_le.mp h).1]

end MarkedUnit

end Q484.Height
