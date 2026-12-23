import Q484.Crystal.Legendre
import JPackFlexJetConstant
import JPackFlexJetFrame
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

noncomputable def flexJetAction (u a h : K) : entry77Ring u →+ entry77Ring u where
  toFun f := algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h f
  map_zero' := by rw [map_zero,mul_zero]
  map_add' := by intro f g; rw [map_add,mul_add]

theorem flexJetAction_prod (u a h : K) (f g : entry77Ring u) :
    flexJetAction u a h (f*g) = flexJetAction u a h f*g + f*flexJetAction u a h g := by
  change algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h (f * g) =
    (algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h f) * g +
      f * (algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h g)
  rw [flexJetD_prod, mul_add]
  congr 1 <;> ac_rfl

theorem flexJetAction_constant (u a h : K) (hh : h ≠ 0) (ha : a ≠ 0) (ha' : a ≠ 1)
    (f : entry77Ring u) (hf : flexJetAction u a h f = 0) :
    entry77Endpoint u f = entry77Center u f := by
  refine flexJetConstant u a h ha ha' f ?_
  let φ := algebraMap K (entry77Ring u)
  change φ (h⁻¹) * flexJetD u a h f = 0 at hf
  calc
    flexJetD u a h f = (φ h * φ (h⁻¹)) * flexJetD u a h f := by
      rw [← map_mul, mul_inv_cancel₀ hh, map_one, one_mul]
    _ = 0 := by rw [mul_assoc, hf, mul_zero]

theorem flexJetAction_coords (δ a h : K) (hh : h ≠ 0) :
    let u := δ/h
    let x := flexX u a h
    entry77Center u x = a ∧ entry77Endpoint u x = a+δ ∧
    flexJetAction u a h x = 2*x*(x-1) ∧
    ∀ b : K, flexJetAction u a h (algebraMap K (entry77Ring u) b) = 0 := by
  intro u x
  let φ := algebraMap K (entry77Ring u)
  have cancel : φ (h⁻¹) * φ h = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hh, map_one]
  refine ⟨flexX_center u a h, flexX_endpoint δ a h hh, ?_, fun b => ?_⟩
  · change φ (h⁻¹) * flexJetD u a h (flexX u a h) = _
    rw [flexJetD_dx, ← mul_assoc, cancel, one_mul]
  · change φ (h⁻¹) * flexJetD u a h (algebraMap K (entry77Ring u) b) = 0
    rw [flexJetD_dc, mul_zero]

set_option maxHeartbeats 1800000 in
theorem flexJetAction_pair (δ a s e : K) (ha : a ≠ 0) (ha' : a ≠ 1) (hs : s ≠ 0) (n : ℕ) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let D := flexJetD u a h
    let A := entry77GaugeA x
    let φ := algebraMap K (entry77Ring u)
    ∀ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77Center u) = 1 →
      Y.map D = φ h • (!![A 0 0,(φ s)^2*A 0 1;(φ (s⁻¹))^2*A 1 0,A 1 1] * Y) →
      let Z := !![φ (s⁻¹),0;0,φ s] * Y * !![φ s,0;0,φ (s⁻¹)]
      let T := entry77GaugeU x * Z * !![1,0;φ (e-entry77Center u (entry77GaugeR x)),1]
      let action := flexJetAction u a h
      entry77Endpoint u (T 0 0) * entry77Endpoint u (action (T 0 1)) -
        entry77Endpoint u (T 0 1) * entry77Endpoint u (action (T 0 0)) = 1 := by
  intro h u x D A φ Y centerY diffY Z T action
  have frame := flexJetFrame δ a s e hs n Y centerY diffY
  have initial : entry77Center u (action (T 0 0)) = e ∧
      entry77Center u (action (T 0 1)) = 1 := frame.2.2.2
  have scalar (j : Fin 2) :
      action (action (T 0 j)) = -(x * (x - 1)) * T 0 j := (frame.1 j).2
  have hn : h ≠ 0 := pow_ne_zero n (by norm_num)
  refine Q484.Crystal.legendre_wronskian action (flexJetAction_prod u a h)
    (entry77Center u).toRingHom (entry77Endpoint u).toRingHom
    (flexJetAction_constant u a h hn ha ha') (T 0 0) (T 0 1) x
    (scalar 0) (scalar 1) frame.2.1 frame.2.2.1 initial.2

end Q484.Katz
