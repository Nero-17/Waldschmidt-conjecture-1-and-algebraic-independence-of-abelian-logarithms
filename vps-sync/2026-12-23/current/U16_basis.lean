import Q484.Signed.Matrix
import Q484.Signed.FieldUnits
import Q484.SignedOrders.Irreducible

namespace Q484.Signed
set_option maxHeartbeats 1200000

theorem u16EigenRows {L W : Type*} [Field L] [AddCommGroup W] [Module L W]
    (P α β : L) (hp : P ≠ 0) (hab : α * β = P)
    (F : W →ₗ[L] W) (ω x y : W) (hw : ω = x + y)
    (hx : F x = α⁻¹ • x) (hy : F y = β⁻¹ • y) :
    (-(β^2) / P^2) • x + (-(α^2) / P^2) • y = -F (F ω) ∧
    (β^3 / P^2) • x + (α^3 / P^2) • y = P • F (F (F ω)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signedRootRows P α β hp hab
  rw [h₁,h₂,h₃,h₄,hw]
  simp only [map_add,hx,hy,map_smul,smul_add,neg_smul,neg_add,mul_smul,pow_succ,pow_zero,one_smul]
  exact ⟨True.intro, True.intro⟩

theorem u16Basis {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    (A B C D : ℚ_[p]) (ht : A + D = (a : ℚ_[p]) / p)
    (hd : A * D - B * C = 1 / (p : ℚ_[p])) :
    let P : ℚ_[p] := p
    let b : ℚ_[p] := a
    let M := signedMatrix P b
    let F : Matrix (Fin 2) (Fin 2) ℚ_[p] := !![0, -(1/P); 1, b/P]
    B ≠ 0 ∧ D = b/P - A ∧ C = (A*(b/P-A)-1/P)/B ∧
    IsUnit ((p : ℤ_[p]) - ((a : ℤ_[p])-1)^2) ∧ IsUnit ((2 : ℤ_[p])-a) ∧
    !![(-1 : ℚ_[p]),0;0,1/P] * (!![b,1;-P,0] - 1)^2 = M ∧
    F^2 * !![-1,0;0,P] * M = (1-F)^2 ∧
    M.det = -((P+1-b)^2)/P ∧ M.det ≠ 0 ∧
    M 0 1 / M 0 0 ≠ M 1 1 / M 1 0 ∧
    signedSlope A B (M 0 0) (M 0 1) ≠ signedSlope A B (M 1 0) (M 1 1) := by
  intro P b M F
  have hn : P ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hs (t : ℚ_[p]) : t^2 - b/P*t + 1/P ≠ 0 := by
    intro e
    apply signed_no_padic_root p a ha (P*t)
    change (P*t)^2 - b*(P*t) + P = 0
    calc
      _ = P^2 * (t^2 - b/P*t + 1/P) := by field_simp [hn]
      _ = 0 := by rw [e,mul_zero]
  obtain ⟨hB,hD,hC⟩ := signedFrobEntries P b A B C D ht hd hs
  obtain ⟨u,w,_⟩ := signedUnits hp a ha
  obtain ⟨hu,hw,hz⟩ := signedFieldNonzero ℚ_[p] hp a ha
  have det : M.det = -((P+1-b)^2)/P := signedMatrix_det P b hn
  have ne : M.det ≠ 0 := det.trans_ne (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hz)) hn)
  have hsl : signedSlope A B (M 0 0) (M 0 1) ≠ signedSlope A B (M 1 0) (M 1 1) := by
    rw [Matrix.det_fin_two] at ne
    exact signedSlope_ne A B _ _ _ _ hu hw hB ne
  refine ⟨hB,hD,hC,u,w,signedMatrix_eq P b hn,signedChange P b hn,det,ne,?_,hsl⟩
  intro e
  apply hsl
  unfold signedSlope
  rw [e]

#print axioms u16EigenRows
#print axioms u16Basis
end Q484.Signed
