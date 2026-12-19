import Q484.HeightFull.PicIdealFamily

namespace Q484.HeightFull
open scoped TensorProduct
variable {K A B L : Type*} [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [Algebra K A] [Algebra K B] [Field L]

/-- Two denominators coming from different factors can be removed simultaneously. -/
theorem picIdealBiaffine (φ : A ⊗[K] B →+* L) (inj : Function.Injective φ)
    (z : L) (a : A) (b : B) (ha : a ≠ 0) (hb : φ (1 ⊗ₜ[K] b) ≠ 0)
    (u v : A ⊗[K] B) (hu : φ u = φ (a ⊗ₜ[K] 1) * z)
    (hv : φ v = φ (1 ⊗ₜ[K] b) * z) : ∃ w, φ w = z := by
  obtain ⟨p,hp⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.mul K A a) (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ ha))
  have pa (x : A) : p (a*x) = x := DFunLike.congr_fun hp x
  let P := TensorProduct.map p (LinearMap.id : B →ₗ[K] B)
  have left (x : A ⊗[K] B) : P ((a ⊗ₜ[K] (1:B)) * x) = x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add,map_add,hx,hy]
    | tmul x y => simp only [P,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
        TensorProduct.map_tmul,LinearMap.id_apply,pa]
  have right (x : A ⊗[K] B) : P (((1:A) ⊗ₜ[K] b) * x) = ((1:A) ⊗ₜ[K] b) * P x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
    | tmul x y => simp only [P,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
        TensorProduct.map_tmul,LinearMap.id_apply]
  have cross : (a ⊗ₜ[K] (1:B)) * v = ((1:A) ⊗ₜ[K] b) * u := by
    apply inj
    rw [map_mul,map_mul,hu,hv,mul_left_comm]
  refine ⟨P u,mul_left_cancel₀ hb ?_⟩
  rw [← map_mul,← right,← cross,left,hv]

/-- The frame domain can be smaller than a rectangle. The common denominator
    s, a unit in its ring R, may depend on the coefficient or its inverse. -/
theorem picIdealBiaffineUnit {R : Type*} [CommRing R]
    (ι : A ⊗[K] B →+* R) (ψ : R →+* L) (hψ : Function.Injective ψ)
    (φ : A ⊗[K] B →+* L) (inj : Function.Injective φ) (comm : ∀ x, ψ (ι x) = φ x)
    (z : Lˣ)
    (clear : ∀ w : L, w = z.val ∨ w = (z⁻¹).val →
      ∃ (a : A) (b : B) (s u v : A ⊗[K] B), IsUnit (ι s) ∧ a ≠ 0 ∧ φ (1 ⊗ₜ[K] b) ≠ 0 ∧
        φ u = φ (a ⊗ₜ[K] 1) * (φ s * w) ∧ φ v = φ (1 ⊗ₜ[K] b) * (φ s * w)) :
    ∃ d : Rˣ, ψ d.val = z.val := by
  have h (w : L) (hw : w = z.val ∨ w = (z⁻¹).val) : ∃ x, ψ x = w := by
    obtain ⟨a,b,s,u,v,⟨d,hd⟩,ha,hb,hu,hv⟩ := clear w hw
    obtain ⟨x,hx⟩ := picIdealBiaffine φ inj (φ s * w) a b ha hb u v hu hv
    refine ⟨(d⁻¹).val * ι x,?_⟩
    have hd' : (d⁻¹).val * d.val = 1 := d.inv_val
    rw [map_mul,comm,hx,← comm s,← hd,← mul_assoc,← map_mul,hd',map_one,one_mul]
  obtain ⟨x,hx⟩ := h _ (Or.inl rfl)
  obtain ⟨y,hy⟩ := h _ (Or.inr rfl)
  have xy : x*y = 1 := hψ (by rw [map_mul,hx,hy,map_one]; exact z.val_inv)
  exact ⟨⟨x,y,xy,by rw [mul_comm,xy]⟩,hx⟩

#print axioms picIdealBiaffine
#print axioms picIdealBiaffineUnit
end Q484.HeightFull
