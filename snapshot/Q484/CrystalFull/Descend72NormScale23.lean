import Q484.CrystalFull.Descend72NormChange23

namespace Q484.CrystalFull
open IsLocalRing WeierstrassCurve

theorem descend72NormScale23 {k : Type*} [Field k] (x y : k) (hx : x ≠ 0)
    (compat : y ^ 2 = x ^ 3) :
    ∃ z : kˣ, (z : k) = y / x ∧ (z : k) ^ 2 = x ∧ (z : k) ^ 3 = y := by
  have hy : y ≠ 0 := by
    intro h
    apply pow_ne_zero 3 hx
    rw [← compat, h, zero_pow (by decide : 2 ≠ 0)]
  refine ⟨Units.mk0 (y / x) (div_ne_zero hy hx), rfl, ?_, ?_⟩
  · change (y / x) ^ 2 = x
    rw [div_pow, compat, div_eq_iff (pow_ne_zero 2 hx)]
    ring
  · change (y / x) ^ 3 = y
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hx), ← compat]
    ring

theorem descend72NormScaleChange23 {R k : Type*} [CommRing R] [IsLocalRing R]
    [Field k] (a : Fin 6 → R) (h5 : IsUnit (a 5)) (φ : ResidueField R →+* k)
    (W : WeierstrassCurve k) [W.IsElliptic] (x y r v w : k) (hx : x ≠ 0)
    (compat : y ^ 2 = φ (residue R (a 5)) * x ^ 3)
    (change : ∀ z : kˣ, (z : k) ^ 2 = φ (residue R (a 5)) * x →
      (z : k) ^ 3 = φ (residue R (a 5)) * y →
      (descend72NormCurveN7 (residue R ∘ a)).map φ =
        (⟨z, r, v, w⟩ : VariableChange k) • W) :
    ∃ T : VariableChange k, (T.u : k) = y / x ∧ T.r = r ∧ T.s = v ∧ T.t = w ∧
      ((descend72NormCurveN7 a).map (residue R)).map φ = T • W ∧
      T⁻¹ • ((descend72NormCurveN7 a).map (residue R)).map φ = W ∧
      (descend72NormCurveN7 a).IsElliptic := by
  let d := φ (residue R (a 5))
  have hd : d ≠ 0 := ((h5.map (residue R)).map φ).ne_zero
  have h : (d * y) ^ 2 = (d * x) ^ 3 := by
    change y ^ 2 = d * x ^ 3 at compat
    rw [mul_pow, compat]
    ring
  obtain ⟨z, hz, h2, h3⟩ := descend72NormScale23 (d * x) (d * y) (mul_ne_zero hd hx) h
  have ratio : (z : k) = y / x := hz.trans (mul_div_mul_left y x hd)
  obtain ⟨forward, backward, ell⟩ :=
    descend72NormChange23 a φ W ⟨z, r, v, w⟩ (change z h2 h3)
  exact ⟨⟨z, r, v, w⟩, ratio, rfl, rfl, rfl, forward, backward, ell⟩

#print axioms descend72NormScale23
#print axioms descend72NormScaleChange23
end Q484.CrystalFull
