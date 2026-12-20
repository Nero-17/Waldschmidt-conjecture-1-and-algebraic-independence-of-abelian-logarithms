import Q484.HeightFull.PointTransport
namespace Q484.Height.PointBiextension
variable {A L : Type} [AddCommGroup A] [Field L] [Algebra L ℂ]
  (D : PointBiextension A L) (N : ℕ)

/-- In the covering coordinate c of one geometric lift, reducing either
period back to zero uses the inverse transition of the reciprocal sigma
quotient. Both powers contain the same c^N, which need not be algebraic. -/
def Cover (t a : killedBy N A) (ω₁ ω₂ η₁ η₂ : ℂ) : Prop :=
  ∃ (x : D.H t.val) (m : Additive Lˣ) (c : ℂ),
    D.π t.val x = a.val ∧ N • x = D.j t.val m ∧
    algebraMap L ℂ (m.toMul : L) = c^N * Complex.exp (η₁ * (ω₂ / N)) ∧
    algebraMap L ℂ ((D.toricPower N t x).toMul : L) =
      c^N * Complex.exp (η₂ * (ω₁ / N))

theorem cover_ratio (t a : killedBy N A) {ω₁ ω₂ η₁ η₂ : ℂ}
    (h : D.Cover N t a ω₁ ω₂ η₁ η₂) :
    ∃ m, D.Ratio N t a m ∧ algebraMap L ℂ (m.toMul : L) =
      Complex.exp ((η₂ * ω₁ - η₁ * ω₂) / N) := by
  obtain ⟨x,k,c,hx,nx,h₁,h₂⟩ := h
  refine ⟨D.toricPower N t x-k,⟨x,k,hx,nx,rfl⟩,?_⟩
  change algebraMap L ℂ (((D.toricPower N t x).toMul / k.toMul : Lˣ) : L) = _
  rw [Units.val_div_eq_div_val,map_div₀,div_eq_iff ((map_ne_zero (algebraMap L ℂ)).mpr k.toMul.ne_zero)]
  rw [h₁,h₂,← mul_assoc, mul_comm _ (c^N),mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem cover_diag (a : killedBy N A) {ω₁ η₁ : ℂ}
    (h : D.Cover N a a ω₁ ω₁ η₁ η₁) : D.Ratio N a a 0 := by
  obtain ⟨m,hm,he⟩ := D.cover_ratio N a a h
  simp only [sub_self,zero_div,Complex.exp_zero] at he
  have h0 : m = 0 := by
    apply Additive.toMul.injective
    apply Units.ext
    exact (algebraMap L ℂ).injective (he.trans (map_one _).symm)
  exact h0 ▸ hm

theorem cover_basis (t a : killedBy N A) {ω₁ ω₂ η₁ η₂ : ℂ}
    (h : D.Cover N t a ω₁ ω₂ η₁ η₂)
    (E : ℤ) (he : η₁ * ω₂ - η₂ * ω₁ = 2 * Real.pi * Complex.I * E) :
    ∃ m, D.Ratio N t a m ∧ algebraMap L ℂ (m.toMul : L) =
      Complex.exp (2 * Real.pi * Complex.I * ((-E : ℤ) : ℂ) / N) := by
  rw [Int.cast_neg,mul_neg,← he,neg_sub]
  exact D.cover_ratio N t a h
end Q484.Height.PointBiextension


