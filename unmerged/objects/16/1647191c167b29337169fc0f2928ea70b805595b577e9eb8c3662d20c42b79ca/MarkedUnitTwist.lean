import Q484.AddChange.Cost
import Q484.HeightFull.MarkedUnitFiber
namespace Q484.Height.MarkedUnit
open NumberField Q484.AddChange Real
variable {F I : Type*} [Field F] {d : ℕ}

theorem root_abs (v : AbsoluteValue F ℝ) (ω : Fˣ) (hd : 0 < d) (hω : ω ^ d = 1) :
    v (ω : F) = 1 := by
  have h : v (ω : F) ^ d = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hω,Units.val_one,map_one]
  have hz := congrArg Real.log h
  rw [Real.log_pow,Real.log_one] at hz
  have hp : (d : ℝ) ≠ 0 := by positivity
  have hlog := (mul_eq_zero.mp hz).resolve_left hp
  have he := Real.exp_log (v.pos ω.ne_zero)
  rw [hlog,Real.exp_zero] at he
  exact he.symm

theorem twist_abs (v : AbsoluteValue F ℝ) (ω : Fˣ) (hd : 0 < d) (hω : ω ^ d = 1) (y : F) :
    v ((↑ω⁻¹ : F) * y) = v y := by
  rw [map_mul,root_abs v ω⁻¹ hd (by rw [inv_pow,hω,inv_one]),one_mul]

theorem twist_inverse (v : AbsoluteValue F ℝ) (ω y : Fˣ) (hd : 0 < d) (hω : ω ^ d = 1) :
    v (↑(ω⁻¹ * y)⁻¹ : F) = v (↑y⁻¹ : F) := by
  rw [mul_inv,inv_inv,Units.val_mul,map_mul,root_abs v ω hd hω,one_mul]

theorem twist_projective (v : AbsoluteValue F ℝ) (ω : I → Fˣ)
    (hd : 0 < d) (hω : ∀ i, ω i ^ d = 1) (x : I → F) (i j : I) :
    v ((↑(ω i)⁻¹ * x i) / (↑(ω j)⁻¹ * x j)) = v (x i / x j) := by
  rw [map_div₀,map_div₀,twist_abs v _ hd (hω i),twist_abs v _ hd (hω j)]

theorem twist_fixed (ω y : Fˣ) (hω : ω ^ d = 1) :
    (ω⁻¹ * y) ^ d = y ^ d := by rw [mul_pow,inv_pow,hω,inv_one,one_mul]

theorem twist_complex (σ : F →+* ℂ) (ω : Fˣ) (hd : 0 < d) (hω : ω ^ d = 1) (y : F) :
    ‖σ ((↑ω⁻¹ : F) * y)‖ = ‖σ y‖ :=
  twist_abs (NumberField.place σ) ω hd hω y

theorem twist_size (v : AbsoluteValue F ℝ) (ω : I → Fˣ)
    (hd : 0 < d) (hω : ∀ i, ω i ^ d = 1) (x : I → F) :
    size (fun i => ↑(ω i)⁻¹ * x i) v = size x v := by
  unfold size
  apply iSup_congr
  rintro (_|i)
  · rfl
  · exact twist_abs v _ hd (hω i) _

theorem twist_affineHeight [NumberField F] [Fintype I] (ω : I → Fˣ)
    (hd : 0 < d) (hω : ∀ i, ω i ^ d = 1) (x : I → F) :
    affineHeight (fun i => ↑(ω i)⁻¹ * x i) = affineHeight x := by
  classical
  let s := (size_finite x).toFinset
  have hs : ∀ v : FinitePlace F, v ∉ s → size x v.1 = 1 := by
    intro v hv
    by_contra ne
    exact hv (((size_finite x).mem_toFinset).mpr ne)
  rw [← cost_eq_affineHeight x s hs,
      ← cost_eq_affineHeight _ s (fun v hv => (twist_size v.1 ω hd hω x).trans (hs v hv))]
  simp only [logSize, twist_size _ ω hd hω x]

theorem twist_fiberCost [NumberField F] {J A : Type*} [Fintype J] [Finite A]
    (g : J → MvPolynomial I F) (p : A → MvPolynomial (Fin 3 × I) F)
    (n : ℕ) (b ω : J → Fˣ) (hd : 0 < d) (hω : ∀ i, ω i ^ d = 1) (v : FinitePlace F) :
    fiberCost g p n (fun j => (ω j)⁻¹ * b j) v = fiberCost g p n b v := by
  unfold fiberCost
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a : ℝ => |log a|) (twist_abs v.1 _ hd (hω i) (b i))

theorem twist_cocycle (x y z c α β γ : Fˣ) (h : z = x * y * c) :
    γ⁻¹ * z = (α⁻¹ * x) * (β⁻¹ * y) * (α * β * γ⁻¹ * c) := by
  rw [h]
  calc
    _ = α⁻¹ * α * (β⁻¹ * β) * (γ⁻¹ * (x * y * c)) := by simp
    _ = _ := by ac_rfl

theorem twist_cocycle_abs (v : AbsoluteValue F ℝ) (α β γ c : Fˣ) (hd : 0 < d)
    (ha : α ^ d = 1) (hb : β ^ d = 1) (hc : γ ^ d = 1) :
    v (↑(α * β * γ⁻¹ * c) : F) = v (c : F) := by
  have hp : (α * β * γ⁻¹) ^ d = 1 := by rw [mul_pow,mul_pow,ha,hb,inv_pow,hc]; simp
  rw [Units.val_mul,map_mul,root_abs v _ hd hp,one_mul]

end Q484.Height.MarkedUnit

