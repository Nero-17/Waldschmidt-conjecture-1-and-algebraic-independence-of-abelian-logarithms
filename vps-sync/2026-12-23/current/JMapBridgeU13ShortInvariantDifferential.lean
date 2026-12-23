import Q484.Signed.SigmaKahlerCoordinates
import Q484.Height.BernardiActualLog

namespace Q484.Height
open Q484.Signed Filter Topology KaehlerDifferential
open scoped Classical
set_option maxHeartbeats 3000000

variable (W : WeierstrassCurve.Affine ℤ)

/- U13Short, line 1575, invariant differential call. Use the minimal W
   and the generic x,y of its function field U over K from Q484Recovery042.
   The constant translation of x is taken over this same base field. -/
theorem u13ShortInvariantDifferential (K : Type*) [Field K] [CharZero K]
    {U : Type*} [Field U] [Algebra K U] (x y : U) :
    let y' := y + ((W.a₁ : U) * x + W.a₃) / 2
    let Y := 2*y + (W.a₁ : U)*x + W.a₃
    2*y' = Y ∧ sigmaInvariantForm K x y' =
      Y⁻¹ • D K U (x + (W.b₂ : U) / 12) := by
  intro y' Y
  letI : CharZero U := charZero_of_injective_algebraMap (algebraMap K U).injective
  have two : 2*y' = Y := by
    unfold y' Y
    ring
  have shift : D K U ((W.b₂ : U) / 12) = 0 := by
    have e : algebraMap K U ((W.b₂ : K) / 12) = (W.b₂ : U) / 12 := by
      rw [map_div₀, map_intCast, map_ofNat]
    rw [← e]
    exact Derivation.map_algebraMap _ _
  refine ⟨two, ?_⟩
  rw [sigmaInvariantForm, two, map_add, shift, add_zero]

variable (p : ℕ) [Fact p.Prime] {P : PowerSeries ℚ}
  (d : SigmaFormalChart (bernardiCurve W) P)
  [TopologicalSpace (W.map (Int.castRingHom ℚ_[p])).Point]

/- U13Short / Q484Recovery042, same marked-point chart. Supply d from
   the completed square, origin from the actual local topology, and ht'
   and hw' from termwise differentiation of these two convergent series
   in the chart. These analytic identifications must be discharged when
   applying this conditional bridge to the original marked points. -/
theorem u13ShortActualDerivative (origin : BernardiOrigin W p) :
    let C := bernardiAnalyticBuild (bernardiChartMap (algebraMap ℚ ℚ_[p]) d)
    ∀ᶠ A in comap (bernardiActualPoint W p) (𝓝 0), A ≠ 0 →
      let z := bernardiActualLog W p d (bernardiActualPoint W p A)
      let X := fun u => C.t u / C.w u + (W.b₂ : ℚ_[p]) / 12
      let Y := ((2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + W.a₃ : ℚ) : ℚ_[p])
      ∃ b dt dw : ℚ_[p],
        b = ((bernardiY A + ((W.a₁ : ℚ)*bernardiX A + W.a₃)/2 : ℚ) : ℚ_[p]) ∧
        C.t z * b = -(bernardiX A : ℚ_[p]) ∧ C.w z * b = -1 ∧
        z ≠ 0 ∧ C.w z ≠ 0 ∧ b ≠ 0 ∧
        X z = (bernardiX A : ℚ_[p]) + (W.b₂ : ℚ_[p]) / 12 ∧
        SeriesValue z (PowerSeries.derivative C.T) dt ∧
        SeriesValue z (PowerSeries.derivative C.W) dw ∧
        dt * C.w z - C.t z * dw = -2 * C.w z ∧
        (dt * C.w z - C.t z * dw) / (C.w z)^2 = 2*b ∧
        2*b = Y ∧
        (HasDerivAt C.t dt z → HasDerivAt C.w dw z → HasDerivAt X Y z) := by
  intro C
  obtain ⟨lim,pts⟩ := bernardi_actual_log W p d origin
  have toPoint : Tendsto (bernardiActualPoint W p)
      (comap (bernardiActualPoint W p) (𝓝 0)) (𝓝 0) := tendsto_comap
  filter_upwards [pts, (lim.comp toPoint).eventually C.values] with A hA hv
  intro hne z X Y
  obtain ⟨b,hb,ht,hw⟩ := hA hne
  change C.t z * b = -(bernardiX A : ℚ_[p]) at ht
  change C.w z * b = -1 at hw
  obtain ⟨dt,dw,hdt,hdw,det⟩ := hv.2.2.2
  change dt * C.w z - C.t z * dw = -2 * C.w z at det
  have nz : C.w z * b ≠ 0 := by rw [hw]; exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨nw,nb⟩ := mul_ne_zero_iff.mp nz
  have nz' : z ≠ 0 := fun h => nw ((congrArg C.w h).trans C.zero_w)
  have val : C.t z / C.w z = (bernardiX A : ℚ_[p]) := by
    apply (div_eq_iff nw).mpr
    apply mul_right_cancel₀ nb
    rw [ht,mul_assoc,hw,mul_neg_one]
  have slope : (dt * C.w z - C.t z * dw) / (C.w z)^2 = 2*b := by
    rw [det,div_eq_iff (pow_ne_zero 2 nw)]
    linear_combination -2 * C.w z * hw
  have two : 2*b = Y := by
    unfold Y
    rw [hb]
    push_cast
    ring
  refine ⟨b,dt,dw,hb,ht,hw,nz',nw,nb,?_,hdt,hdw,det,slope,two,?_⟩
  · unfold X
    rw [val]
  intro ht' hw'
  rw [← two, ← slope]
  exact (ht'.fun_div hw' nw).add_const _

#print axioms u13ShortInvariantDifferential
#print axioms u13ShortActualDerivative
end Q484.Height
