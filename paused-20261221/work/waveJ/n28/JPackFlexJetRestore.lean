import JPackFlexJetD
import JPackFlexRestore
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem flex_restore_eval {R : Type} [CommRing R] [Algebra K R]
    (ev : R →ₐ[K] K) (s : K) (Y : Matrix (Fin 2) (Fin 2) R) :
    (!![algebraMap K R (s⁻¹),0;0,algebraMap K R s] *
      Y * !![algebraMap K R s,0;0,algebraMap K R (s⁻¹)]).map ev =
      !![s⁻¹,0;0,s] * Y.map ev * !![s,0;0,s⁻¹] := by
  have hm (A B : Matrix (Fin 2) (Fin 2) R) :
      (A*B).map ev = A.map ev * B.map ev := by
    ext i j
    simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,map_add,map_mul]
  have hc (b : K) : ev (algebraMap K R b) = b := ev.commutes b
  have hd (b c : K) :
      (!![algebraMap K R b,0;0,algebraMap K R c] : Matrix (Fin 2) (Fin 2) R).map ev =
        !![b,0;0,c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc]
  rw [hm,hm,hd,hd]

set_option maxHeartbeats 1800000 in
theorem flexJetRestore (δ a s : K) (hs : s ≠ 0) (n : ℕ) :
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
      entry77Center u x = a ∧ entry77Endpoint u x = a+δ ∧
      Z.map (entry77Center u) = 1 ∧
      Z.map (entry77Endpoint u) = !![s⁻¹,0;0,s] * Y.map (entry77Endpoint u) * !![s,0;0,s⁻¹] ∧
      ∀ j : Fin 2, D (D ((entry77GaugeU x * Z) 0 j)) =
        -((φ h)^2*(x*(x-1))) * (entry77GaugeU x * Z) 0 j := by
  intro h u x D A φ Y hY hy Z
  have hh : h ≠ 0 := pow_ne_zero n (by norm_num)
  refine ⟨flexX_center u a h,flexX_endpoint δ a h hh,?_,
    flex_restore_eval (entry77Endpoint u) s Y,?_⟩
  · unfold Z φ
    rw [flex_restore_eval]
    exact flex_restore_initial s (s⁻¹) (mul_inv_cancel₀ hs) _ hY
  · intro j
    exact flex_restore_second D (flexJetD_prod u a h) (φ s) (φ (s⁻¹)) (φ h) (φ (h⁻¹)) x
      (by rw [← map_mul,mul_inv_cancel₀ hs,map_one])
      (flexJetD_dc u a h s) (flexJetD_dc u a h (s⁻¹))
      (by rw [← map_mul,mul_inv_cancel₀ hh,map_one])
      (flexJetD_dc u a h h) (flexJetD_dx u a h) Y hy j

end Q484.Katz
