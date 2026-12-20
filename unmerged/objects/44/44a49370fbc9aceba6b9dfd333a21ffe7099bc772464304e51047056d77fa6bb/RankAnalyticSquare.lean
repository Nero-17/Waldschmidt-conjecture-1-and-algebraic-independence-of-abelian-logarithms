import Q484.Height.BernardiActualLog

namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine

theorem rankAnalyticSquare (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point] (origin : BernardiOrigin W p) :
    let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
    let x := bernardiActualX W p
    let y := bernardiActualY W p
    let T := fun A => bernardiProjectiveT W p (x A) (y A)
    ∃ w : (W.map (Int.castRingHom ℚ_[p])).Point → ℚ_[p], Tendsto w (𝓝 0) (𝓝 0) ∧
      ∀ᶠ A in 𝓝 0,
        w A = T A^3 + E.a₂*T A^2*w A + E.a₄*T A*w A^2 + E.a₆*w A^3 ∧
        (A ≠ 0 → w A * (y A + ((W.a₁ : ℚ_[p])*x A + W.a₃)/2) = -1) := by
  intro E x y T
  let D := fun A => 1 + ((W.a₁ : ℚ_[p])*(x A/y A) + (W.a₃ : ℚ_[p])*(y A)⁻¹)/2
  have c (a : ℚ_[p]) : Tendsto (fun _ : (W.map (Int.castRingHom ℚ_[p])).Point => a)
      (𝓝 0) (𝓝 a) := tendsto_const_nhds
  have hd : Tendsto D (𝓝 0) (𝓝 1) := by
    simpa [D,x,y] using (c 1).add ((((c W.a₁).mul origin.2.1).add
      ((c W.a₃).mul origin.2.2)).div (c 2) (by norm_num))
  let w := fun A => -(y A)⁻¹ / D A
  have hw := origin.2.2.neg.div hd one_ne_zero
  rw [neg_zero, zero_div] at hw
  refine ⟨w, hw, ?_⟩
  filter_upwards [origin.1, hd.eventually (isOpen_ne.mem_nhds (show (1 : ℚ_[p]) ≠ 0 from one_ne_zero))] with A hy hn
  by_cases ha : A = 0
  · subst A
    have ex : x 0 = 0 := rfl
    have ey : y 0 = 0 := rfl
    simp [w, T, bernardiProjectiveT, ex, ey]
  have ny : y A ≠ 0 := hy ha
  have nd : D A ≠ 0 := hn
  let b := y A + ((W.a₁ : ℚ_[p])*x A + W.a₃)/2
  have eb : b = y A * D A := by unfold b D; field_simp
  have nb : b ≠ 0 := eb.symm ▸ mul_ne_zero ny nd
  have ew : w A = -1 / b := by rw [eb]; unfold w; field_simp
  have et : T A = -x A / b := bernardi_projective_t W p _ _ ny
  have eq : (W.map (Int.castRingHom ℚ_[p])).Equation (x A) (y A) := by
    cases A with
    | zero => exact False.elim (ha rfl)
    | some _ _ h => exact h.1
  rw [equation_iff] at eq
  have sq : b^2 = x A^3 + E.a₂*(x A)^2 + E.a₄*x A + E.a₆ := by
    simp only [b,E,bernardiCurve,WeierstrassCurve.map,Int.coe_castRingHom,
      WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆] at eq ⊢
    simp only [map_div₀, map_intCast, map_ofNat] 
    push_cast
    linear_combination eq
  rw [ew,et]
  refine ⟨?_,fun _ => div_mul_cancel₀ _ nb⟩
  calc
    -1/b = b^2 * (-1/b)^3 := by field_simp <;> ring
    _ = _ := by rw [sq]; ring

#print axioms rankAnalyticSquare
end Q484.Height

