import Q484.HeightFull.RigidProductDescent
namespace Q484.Height
variable {G C : Type} [AddCommGroup G] [AddCommGroup C]
    {Λ quasi : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 700000

theorem rankArchCentralPower
    (exp : ℂ →+ C) (baseC : G →+ C) (ontoC : Function.Surjective baseC)
    (exactness : ∀ z, exp z = 0 ↔ ∃ a, Λ a = z)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1))
    (q : ℂ) (value : G → ℂ → ℂ) (unit : value 0 0 = 1)
    (nz : ∀ y z, exp z = baseC y → value y z ≠ 0)
    (shift : ∀ y z, exp z = baseC y → ∀ a,
      value y (z + Λ a) = value y z * Complex.exp (-(quasi a*q)))
    (D : ℂ → ℂ → ℂ) (smooth : ∀ v, Differentiable ℂ (fun z => D z v))
    (mulValue : ∀ y x z w, exp z = baseC y → exp w = baseC x →
      value (y+x) (z+w) = value y z * value x w * D z w)
    (x : G) (z : ℂ) (hz : exp z = baseC x)
    (n : ℕ) (sigma : ℂ → ℂ) (s a : G) (t : ℂ)
    (decomp : n • x = s + a) (ha : baseC a = 0)
    (axis : value a 0 = t)
    (formulaAt : exp (n • z) = baseC s → value s (n • z) = sigmaInverse sigma (n • z) q) :
    t * sigmaInverse sigma (n • z) q = (value x z)^n := by
  have pureMul := rigid_product_descent (Λ:=Λ) (quasi:=quasi) q span
    (fun y w => exp w = baseC y) (by rw [map_zero,map_zero])
    (fun w => by obtain ⟨y,hy⟩ := ontoC (exp w); exact ⟨y,hy.symm⟩)
    (by intro u v w b hw hb; rw [map_add,map_add,hw,hb])
    (by intro y w hw b; rw [map_add,(exactness _).mpr ⟨b,rfl⟩,add_zero,hw])
    value unit nz shift D smooth mulValue
  have hp (k : ℕ) : exp (k • z) = baseC (k • x) := by rw [map_nsmul,hz,map_nsmul]
  have power (k : ℕ) : value (k • x) (k • z) = value x z ^ k := by
    induction k with
    | zero => rw [zero_smul,zero_smul,unit,pow_zero]
    | succ k ih => rw [succ_nsmul,succ_nsmul,pureMul _ _ _ _ (hp k) hz,ih,pow_succ]
  have hs := hp n
  rw [decomp,map_add,ha,add_zero] at hs
  have he := pureMul s a _ 0 hs ((map_zero exp).trans ha.symm)
  rw [add_zero,← decomp,power,formulaAt hs,axis,mul_comm] at he
  exact he.symm
#print axioms rankArchCentralPower
end Q484.Height
