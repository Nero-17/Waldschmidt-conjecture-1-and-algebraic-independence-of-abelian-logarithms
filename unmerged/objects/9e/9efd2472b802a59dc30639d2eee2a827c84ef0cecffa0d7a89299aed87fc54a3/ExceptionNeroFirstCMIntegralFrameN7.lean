import Q484.Crystal.ExceptionNeroFirstIntertwine
namespace Q484.Crystal.NeroFirstCopy

theorem firstCMPositive {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    (red : O →+* k) (ζ : O) (hζ : ζ^3=1) (X : O) :
    red (ζ^2*(X+1)) = red X + 1 := by
  have h : red ζ ^ 3 = 1 := by rw [← map_pow,hζ,map_one]
  have e : red ζ = 1 := by
    apply sub_eq_zero.mp
    by_contra hn
    apply pow_ne_zero 3 hn
    have ht : (3:k) = 0 := by simpa using (CharP.cast_eq_zero k 3)
    linear_combination h + (red ζ - (red ζ)^2) * ht
  rw [map_mul,map_pow,e,map_add,map_one,one_pow,one_mul]

theorem firstCMIntegralFrame {K : Type} [Field K] (ζ π : K) (hζ : ζ^3=1)
    (hp : π^2=ζ-1) (hne : π ≠ 0) :
    (1-ζ^2)/π^2 = ζ^2 ∧
    (∀ X : K, π^2*(ζ^2*(X+1))-1 = ζ^2*(π^2*X-1)) ∧
    (!![π⁻¹,0;π⁻¹,π] : Matrix (Fin 2) (Fin 2) K).det = 1 ∧
    (!![π⁻¹,0;π⁻¹,π] : Matrix (Fin 2) (Fin 2) K) *
      !![ζ^2,0;-(ζ^2)*ζ^2,(ζ^2)^2] =
      !![ζ^2,0;0,(ζ^2)^2] * !![π⁻¹,0;π⁻¹,π] := by
  have h : (1-ζ^2)/π^2 = ζ^2 := by
    apply (div_eq_iff (pow_ne_zero 2 hne)).2
    rw [hp]
    linear_combination -hζ
  refine ⟨h,?_,?_,?_⟩
  · intro X
    rw [hp]
    linear_combination hζ
  · simp [Matrix.det_fin_two,hne]
  · have a := firstShortIntertwine π (ζ^2) hne
    rw [h] at a
    exact a

theorem firstCMNatural {K H : Type} [Field K] [AddCommGroup H] [Module K H]
    (π u : K) (hp : π ≠ 0) (hr : π^2*u = 1-u)
    (T : Module.End K H) (ω ξ : H)
    (hw : T ω = u • ω) (hx : T ξ = (-(u*u)) • ω + u^2 • ξ) :
    T (π⁻¹ • ω) = u • (π⁻¹ • ω) ∧
    T (π⁻¹ • ω + π • ξ) = u^2 • (π⁻¹ • ω + π • ξ) := by
  have he : π⁻¹*u + π*(-(u*u)) = u^2*π⁻¹ := by
    field_simp
    linear_combination -u * hr
  constructor
  · rw [map_smul,hw,smul_comm]
  · rw [map_add,map_smul,map_smul,hw,hx,smul_add,smul_add,
      smul_smul,smul_smul,smul_smul,smul_smul,smul_smul,
      ← add_assoc,← add_smul,he,mul_comm π (u^2)]
#print axioms firstCMPositive
#print axioms firstCMIntegralFrame
#print axioms firstCMNatural
end Q484.Crystal.NeroFirstCopy

