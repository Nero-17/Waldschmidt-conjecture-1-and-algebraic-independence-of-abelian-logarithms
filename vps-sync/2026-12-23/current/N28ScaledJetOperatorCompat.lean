import JPackFlexJetD
import Q484.Katz.Entry77JetScale
import Q484.Katz.Entry77ScaledSolution

namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem n28_flexX_scaled (u a h : K) :
    flexX u a h = entry77ScaledX u a h := rfl

theorem n28_flexD_scaled (u a h : K) (f : entry77Ring u) :
    algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h f =
      entry77ScaledD u a h f := by
  let x := flexX u a h
  let c := algebraMap K (entry77Ring u) (h⁻¹)
  let d : entry77Ring u := ⟨PowerSeries.derivative f.val, entry77Derivative_mem u f⟩
  change c * (2*x*(x-1)*d) = 2*x*(x-1)*c*d
  rw [← mul_assoc, mul_comm c]

theorem n28_flexD_twice (u a h : K) (f : entry77Ring u) :
    let d := fun y => algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h y
    d (d f) = entry77ScaledD u a h (entry77ScaledD u a h f) := by
  intro d
  unfold d
  rw [n28_flexD_scaled, n28_flexD_scaled]

theorem n28_scaled_system (u a h : K) (hh : h ≠ 0)
    (Y : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (sys : Y.map (flexJetD u a h) = algebraMap K (entry77Ring u) h •
      (entry77GaugeA (flexX u a h) * Y)) :
    Y.map (entry77ScaledD u a h) = entry77GaugeA (entry77ScaledX u a h) * Y := by
  let φ := algebraMap K (entry77Ring u)
  have eq : Y.map (entry77ScaledD u a h) = φ (h⁻¹) • Y.map (flexJetD u a h) := by
    apply Matrix.ext
    intro i j
    exact (n28_flexD_scaled u a h (Y i j)).symm
  rw [eq, sys, smul_smul]
  have inv : φ (h⁻¹) * φ h = 1 := by rw [← map_mul, inv_mul_cancel₀ hh, map_one]
  change (φ (h⁻¹) * φ h) • (entry77GaugeA (flexX u a h) * Y) = _
  rw [inv, one_smul, n28_flexX_scaled]

/-- The same matrix supplies the two scalar solutions and their endpoint
rows. The coordinate change is independent of the chosen column. -/
theorem n28_scaledJetOperatorCompat (δ a e : K) (n : ℕ) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let d := fun f => algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h f
    let X := entry77ScaledX u a h
    let D := entry77ScaledD u a h
    ∀ T : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      (∀ j : Fin 2, d (T 0 j) = T 1 j ∧ d (d (T 0 j)) = -(x*(x-1))*T 0 j) →
      entry77Center u (T 0 0) = 1 → entry77Center u (T 0 1) = 0 →
      entry77Center u (d (T 0 0)) = e → entry77Center u (d (T 0 1)) = 1 →
      entry77Center u X = a ∧ entry77Endpoint u X = a + δ ∧
      (∀ j : Fin 2, D (D (T 0 j)) = -(X*(X-1))*T 0 j) ∧
      entry77Center u (T 0 0) = 1 ∧ entry77Center u (T 0 1) = 0 ∧
      entry77Center u (D (T 0 0)) = e ∧ entry77Center u (D (T 0 1)) = 1 ∧
      (∀ j : Fin 2, entry77Endpoint u (D (T 0 j)) = entry77Endpoint u (T 1 j)) ∧
      (entry77Endpoint u (T 0 0) * entry77Endpoint u (d (T 0 1)) -
        entry77Endpoint u (T 0 1) * entry77Endpoint u (d (T 0 0)) = 1 →
       entry77Endpoint u (T 0 0) * entry77Endpoint u (D (T 0 1)) -
        entry77Endpoint u (T 0 1) * entry77Endpoint u (D (T 0 0)) = 1) := by
  intro h u x d X D T frame f0 g0 df0 dg0
  have hd : d = ⇑D := funext (n28_flexD_scaled u a h)
  have hh : h ≠ 0 := pow_ne_zero n (by norm_num)
  rw [hd] at frame df0 dg0 ⊢
  exact ⟨flexX_center u a h, flexX_endpoint δ a h hh, fun j => (frame j).2,
    f0, g0, df0, dg0, fun j => congrArg (entry77Endpoint u) (frame j).1, id⟩

#print axioms n28_flexD_twice
#print axioms n28_scaled_system
#print axioms n28_scaledJetOperatorCompat
end Q484.Katz
