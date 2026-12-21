import Q484.Height.BernardiActualLog
namespace Q484.Height
open Filter Topology Q484.Signed WeierstrassCurve.Affine
open scoped Classical
variable (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]

theorem tenth20Square (A : (W.map (Int.castRingHom ℚ_[p])).Point) (ha : A ≠ 0) :
    let x := bernardiActualX W p A
    let y := bernardiActualY W p A
    let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
    (y + ((W.a₁ : ℚ_[p])*x + W.a₃)/2)^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    dsimp only [bernardiActualX, bernardiActualY, bernardiCurve, WeierstrassCurve.Affine.map, WeierstrassCurve.map,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at he ⊢
    simp only [Int.coe_castRingHom, map_div₀, map_ofNat, map_intCast, map_add, map_mul, map_pow] at he ⊢
    push_cast at he ⊢
    linear_combination he

noncomputable def tenth20Den (A : (W.map (Int.castRingHom ℚ_[p])).Point) : ℚ_[p] :=
  1 + ((W.a₁ : ℚ_[p])*(bernardiActualX W p A / bernardiActualY W p A) +
    (W.a₃ : ℚ_[p])*(bernardiActualY W p A)⁻¹)/2

noncomputable def tenth20Coord (A : (W.map (Int.castRingHom ℚ_[p])).Point) : ℚ_[p] :=
  -(bernardiActualY W p A)⁻¹ / tenth20Den W p A

theorem tenth20Equation (A : (W.map (Int.castRingHom ℚ_[p])).Point) (ha : A ≠ 0) (hy : bernardiActualY W p A ≠ 0)
    (hd : tenth20Den W p A ≠ 0) :
    let t := bernardiProjectiveT W p (bernardiActualX W p A) (bernardiActualY W p A)
    let w := tenth20Coord W p A
    let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
    w = t^3 + E.a₂*t^2*w + E.a₄*t*w^2 + E.a₆*w^3 := by
  let x := bernardiActualX W p A
  let y := bernardiActualY W p A
  let b := y + ((W.a₁ : ℚ_[p])*x + W.a₃)/2
  let E := (bernardiCurve W).map (algebraMap ℚ ℚ_[p])
  have hb : b = y * tenth20Den W p A := by
    unfold b y x tenth20Den
    field_simp
    <;> ring
  have hn : b ≠ 0 := hb.symm ▸ mul_ne_zero hy hd
  have hw : tenth20Coord W p A = -1/b := by
    rw [hb]
    simp [tenth20Coord, y, div_eq_mul_inv, mul_comm]
  have sq : b^2 = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆ := tenth20Square W p A ha
  dsimp only
  rw [hw, bernardi_projective_t W p _ _ hy]
  change -1/b = (-x/b)^3 + E.a₂*(-x/b)^2*(-1/b) + E.a₄*(-x/b)*(-1/b)^2 + E.a₆*(-1/b)^3
  calc
    -1/b = b^2 * (-1/b)^3 := by field_simp <;> ring
    _ = _ := by rw [sq]; ring

variable {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P)
    [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]

theorem tenth20CompletedKernel (origin : BernardiOrigin W p) :
    ∀ᶠ A in 𝓝 (0 : (W.map (Int.castRingHom ℚ_[p])).Point), bernardiActualLog W p d A = 0 → A = 0 := by
  have c (a : ℚ_[p]) : Tendsto (fun _ : (W.map (Int.castRingHom ℚ_[p])).Point => a) (𝓝 0) (𝓝 a) := tendsto_const_nhds
  have hd : Tendsto (tenth20Den W p) (𝓝 0) (𝓝 1) := by
    have h := (c 1).add ((((c W.a₁).mul origin.2.1).add
      ((c W.a₃).mul origin.2.2)).div (c 2) (by norm_num))
    simp only [mul_zero, add_zero, zero_div] at h
    exact h
  have hw : Tendsto (tenth20Coord W p) (𝓝 0) (𝓝 0) := by
    have h := origin.2.2.neg.div hd one_ne_zero
    simp only [neg_zero, zero_div] at h
    exact h
  have ht := bernardi_projective_t_tendsto W p origin.2.1 origin.2.2
  have hi := (bernardi_chart_inverse p (bernardiChartMap (algebraMap ℚ ℚ_[p]) d) ht hw).2
  filter_upwards [origin.1,hi,hd.eventually
    (continuousAt_id.eventually_ne (show id (1 : ℚ_[p]) ≠ 0 from one_ne_zero))]
    with A hy he hn hz
  by_contra ha
  have eq := (he (tenth20Equation W p A ha (hy ha) hn)).2
  unfold bernardiActualLog at hz
  rw [hz, BernardiAnalytic.zero_w] at eq
  exact (div_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hy ha))) hn) eq.symm

#print axioms tenth20CompletedKernel
end Q484.Height




