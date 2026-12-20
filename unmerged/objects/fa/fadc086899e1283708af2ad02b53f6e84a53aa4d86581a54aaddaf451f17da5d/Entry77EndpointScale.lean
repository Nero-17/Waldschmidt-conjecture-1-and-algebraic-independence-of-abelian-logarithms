import Q484.Katz.Entry77Endpoint
import Q484.Katz.Entry77JetScale

namespace Q484.Katz
open Q484.CrystalFull PowerSeries Matrix
attribute [local instance] powerSeriesCharZero
set_option maxHeartbeats 2000000

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]

private theorem scaled_const_mul (u c δ : K) (Z W : Matrix (Fin 2) (Fin 2) K)
    (L : Matrix (Fin 2) (Fin 2) (entry77Ring u)) :
    (Z.map (algebraMap K (entry77Ring u)) * L * W.map (algebraMap K (entry77Ring u))).map
      (entry77ScaledD u c δ) =
    Z.map (algebraMap K (entry77Ring u)) * L.map (entry77ScaledD u c δ) *
      W.map (algebraMap K (entry77Ring u)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add,
    entry77Scaled_prod, entry77Scaled_dc, zero_mul, mul_zero, add_zero, zero_add]

theorem entry77EndpointScale (u c ρ δ : K) (hρ : ρ ≠ 0) (A B : Polynomial K)
    (T : Matrix (Fin 2) (Fin 2) K) (h : TransportLineEndpoint A B u T)
    (gauge : ∀ hd : (A^3-27*B^2).eval 0 ≠ 0,
      let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B hd
      let x := C c + C δ * X
      let Z := !![C ρ,0;0,-C ρ⁻¹]
      Z * ((2*x*(x-1)*C δ⁻¹) • !![r.α,r.β;-r.k,-r.α]) = entry77GaugeA x * Z) :
    ∃ Y : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      Y.map (entry77ScaledD u c δ) = entry77GaugeA (entry77ScaledX u c δ) * Y ∧
      Y.map (entry77Center u) = 1 ∧
      Y.map (entry77Endpoint u) = !![ρ,0;0,-ρ⁻¹] * T * !![ρ⁻¹,0;0,-ρ] := by
  obtain ⟨hd,L,conv,endpoint,init,flow⟩ := h
  let Y : Matrix (Fin 2) (Fin 2) (entry77Ring u) := Matrix.of fun i j => ⟨L i j,conv i j⟩
  let Z := !![ρ,0;0,-ρ⁻¹]
  let W := !![ρ⁻¹,0;0,-ρ]
  let g := algebraMap K (entry77Ring u)
  have ev (e : entry77Ring u →ₐ[K] K) (M : Matrix (Fin 2) (Fin 2) K) :
      (M.map g).map e = M := by
    apply Matrix.ext
    intro i j
    exact e.commutes _
  refine ⟨Z.map g * Y * W.map g,?_,?_,?_⟩
  rotate_left
  · have he : Y.map (entry77Center u) = 1 := init
    rw [Matrix.map_mul,Matrix.map_mul,ev,ev,he,mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z,W,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.vecMul,dotProduct,hρ]
  · have he : Y.map (entry77Endpoint u) = T := endpoint
    rw [Matrix.map_mul,Matrix.map_mul,ev,ev,he]
  rw [scaled_const_mul]
  suffices hsys : Z.map g * Y.map (entry77ScaledD u c δ) =
      entry77GaugeA (entry77ScaledX u c δ) * Z.map g * Y by
    rw [hsys]
    simp only [Matrix.mul_assoc,g]
  let f := (entry77Ring u).val.toRingHom
  have hz : (Z.map g).map f = !![C ρ,0;0,-C ρ⁻¹] := by
    change Z.map (PowerSeries.C : K →+* PowerSeries K) = _
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  suffices he : (Z.map g * Y.map (entry77ScaledD u c δ)).map f =
      (entry77GaugeA (entry77ScaledX u c δ) * Z.map g * Y).map f by
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun M => M i j) he)
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,hz,entry77GaugeA_map]
  let x := C c + C δ * X
  have hx : f (entry77ScaledX u c δ) = x := entry77ScaledX_val u c δ
  have hdY : (Y.map (entry77ScaledD u c δ)).map f =
      (2*x*(x-1)*C δ⁻¹) • L.map derivative := by
    apply Matrix.ext
    intro i j
    change (entry77ScaledD u c δ (Y i j) : PowerSeries K) = _
    rw [entry77ScaledD_apply,entry77ScaledX_val]
    rfl
  rw [hx,hdY,flow,← Matrix.smul_mul,← Matrix.mul_assoc,gauge hd]
  rfl

#print axioms entry77EndpointScale
end Q484.Katz

