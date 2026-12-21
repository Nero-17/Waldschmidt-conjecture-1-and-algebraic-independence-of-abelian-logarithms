import JPackFlexJetInitial
import Q484.Katz.Entry77Constant
namespace Q484.Katz
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem flexJetConstant (u a h : K) (ha : a ≠ 0) (ha' : a ≠ 1)
    (f : entry77Ring u) (hf : flexJetD u a h f = 0) :
    entry77Endpoint u f = entry77Center u f := by
  have ht : (flexX u a h : PowerSeries K)*((flexX u a h : PowerSeries K)-1) ≠ 0 := by
    intro hz
    have hz' : flexX u a h * (flexX u a h - 1) = 0 := Subtype.ext hz
    have hum := congrArg (entry77Center u) hz'
    rw [map_mul,map_sub,map_one,flexX_center,map_zero] at hum
    exact mul_ne_zero ha (sub_ne_zero.mpr ha') hum
  have hd : entry77D (flexX u a h : PowerSeries K) f.val = 0 :=
    congrArg (fun g : entry77Ring u => g.val) hf
  have hc : f = algebraMap K (entry77Ring u) (PowerSeries.constantCoeff f.val) :=
    Subtype.ext (entry77_eq_constant ht hd)
  rw [hc,AlgHom.commutes,AlgHom.commutes]

set_option maxHeartbeats 1800000 in
theorem flexJetWronskian (δ a s e : K) (ha : a ≠ 0) (ha' : a ≠ 1) (hs : s ≠ 0) (n : ℕ) :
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
      (T.map (entry77Endpoint u)).det = 1 := by
  intro h u x D A φ Y hY hy Z T
  have init : T.map (entry77Center u) = !![1,0;e,1] :=
    (flexJetInitial δ a s e hs n Y hY hy).1
  have sys : T.map D = φ h • (!![0,1;-(x*(x-1)),0] * T) :=
    (flexJetInitial δ a s e hs n Y hY hy).2
  have fst (j : Fin 2) : D (T 0 j) = φ h * T 1 j := by
    change (T.map D) 0 j = _
    rw [sys]
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp
  have snd (j : Fin 2) : D (T 1 j) = φ h * (-(x*(x-1))*T 0 j) := by
    change (T.map D) 1 j = _
    rw [sys]
    rw [Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Fin.sum_univ_two]
    simp
  have hw : D T.det = 0 := by
    have prod (f g : entry77Ring u) : D (f*g) = D f*g+f*D g := flexJetD_prod u a h f g
    rw [Matrix.det_fin_two,map_sub,prod,prod,fst,snd,fst,snd]
    ring
  have he := flexJetConstant u a h ha ha' T.det hw
  have hc := congrArg Matrix.det init
  simp only [Matrix.det_fin_two,Matrix.map_apply] at hc ⊢
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,map_sub,map_mul,map_mul] at he
  rw [he,hc]
  simp

end Q484.Katz
