import Q484.Katz.Entry77Jet
namespace Q484.Katz
open PowerSeries
noncomputable section
variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]

def flexX (u a h : K) : entry77Ring u :=
  algebraMap K (entry77Ring u) a + algebraMap K (entry77Ring u) h * entry77X u 0

theorem flexX_center (u a h : K) : entry77Center u (flexX u a h) = a := by
  rw [flexX,map_add,map_mul,AlgHom.commutes,AlgHom.commutes,entry77X_center,mul_zero,add_zero]
  rfl

theorem flexX_endpoint (δ a h : K) (hh : h ≠ 0) :
    entry77Endpoint (δ/h) (flexX (δ/h) a h) = a+δ := by
  rw [flexX,map_add,map_mul,AlgHom.commutes,AlgHom.commutes,entry77X_endpoint,
    zero_add]
  change a + h * (δ / h) = a + δ
  rw [mul_div_cancel₀ _ hh]

variable [CompleteSpace K]
def flexJetD (u a h : K) : entry77Ring u →+ entry77Ring u where
  toFun f := 2*flexX u a h*(flexX u a h-1)*⟨derivative f.val,entry77Derivative_mem u f⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (entry77D (flexX u a h : PowerSeries K))
  map_add' := by
    intro f g
    apply Subtype.ext
    exact map_add (entry77D (flexX u a h : PowerSeries K)) f.val g.val

theorem flexJetD_prod (u a h : K) (f g : entry77Ring u) :
    flexJetD u a h (f*g) = flexJetD u a h f*g+f*flexJetD u a h g := by
  apply Subtype.ext
  exact entry77D_prod (flexX u a h : PowerSeries K) f.val g.val

theorem flexJetD_dc (u a h b : K) :
    flexJetD u a h (algebraMap K (entry77Ring u) b) = 0 := by
  apply Subtype.ext
  change 2*(flexX u a h : PowerSeries K)*((flexX u a h : PowerSeries K)-1)*derivative (C b) = 0
  rw [derivative_C,mul_zero]

theorem flexJetD_dx (u a h : K) :
    flexJetD u a h (flexX u a h) =
      algebraMap K (entry77Ring u) h * (2*flexX u a h*(flexX u a h-1)) := by
  apply Subtype.ext
  let x := (flexX u a h : PowerSeries K)
  change 2*x*(x-1)*derivative (C a+C h*(C 0+X)) = C h*(2*x*(x-1))
  rw [map_add,derivative_C,Derivation.leibniz,derivative_C,map_add,
    derivative_C,derivative_X]
  simp [smul_eq_mul,mul_comm]

end
end Q484.Katz
