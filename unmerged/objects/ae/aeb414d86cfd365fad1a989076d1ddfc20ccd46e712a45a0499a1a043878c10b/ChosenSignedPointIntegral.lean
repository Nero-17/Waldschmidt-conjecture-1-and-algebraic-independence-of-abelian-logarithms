import Q484.HeightFull.HValueJetCoset
import Q484.HeightFull.DivisionIntegralSlope
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 2200000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

theorem signed_point_integral_fin (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (h₂ : IsIntegral ℤ E.b₂) (h₄ : IsIntegral ℤ E.b₄) (h₆ : IsIntegral ℤ E.b₆)
    (hx : ∀ P, N • P = 0 → P ≠ 0 →
      IsIntegral ℤ ((N:F)^2 * affineCoords E.toAffine (jetLabelPoint e P) false))
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    ∀ i : Fin 3, IsIntegral ℤ (((12*N^4:ℕ):F) * ![x+E.b₂/12,2*y+E.a₁*x+E.a₃,b T] i) := by
  intro x y i
  have hnF : IsIntegral ℤ (N:F) := isIntegral_natCast _
  have h12 : IsIntegral ℤ (12:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 12)
  have hx' (U) (hu : N • U = 0) (nu : U ≠ 0) :
      IsIntegral ℤ (((N^2:ℕ):F)*affineCoords E.toAffine (jetLabelPoint e U) false) := by
    rw [Nat.cast_pow]; exact hx U hu nu
  fin_cases i
  · change IsIntegral ℤ (((12*N^4:ℕ):F)*(x+E.b₂/12))
    convert ((h12.mul (hnF.pow 2)).mul (hx T ht nt)).add ((hnF.pow 4).mul h₂) using 1
    simp only [x,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · have nz : jetLabelPoint e T ≠ 0 := by
      rw [jetLabelPoint_val e T ht]
      intro he
      have eq : e.symm ⟨T,ht⟩ = 0 := Subtype.ext he
      exact nt (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
    have curve : (2*y+E.a₁*x+E.a₃)^2 = 4*x^3+E.b₂*x^2+2*E.b₄*x+E.b₆ := by
      unfold x y
      generalize jetLabelPoint e T = U at nz ⊢
      cases U with
      | zero => exact (nz rfl).elim
      | some u v hv =>
        change (2*v+E.a₁*u+E.a₃)^2 = 4*u^3+E.b₂*u^2+2*E.b₄*u+E.b₆
        rw [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
        linear_combination 4 * ((E.toAffine.equation_iff ..).mp hv.1)
    change IsIntegral ℤ (((12*N^4:ℕ):F)*(2*y+E.a₁*x+E.a₃))
    convert h12.mul (division_ord_integral (N^2) _ _ _ _ _ (hx' T ht nt) h₂ h₄ h₆ curve) using 1
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · change IsIntegral ℤ (((12*N^4:ℕ):F)*b T)
    obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
    let s := fun i : ℕ => b (R+i • T) + b T - b (R+i • T+T)
    have tel := trace_slope_telescope b R T N s ht (by
      intro i _
      simp only [s,add_nsmul,one_nsmul,← add_assoc]
      ring)
    have hs (i : ℕ) : IsIntegral ℤ (12*((N^2:ℕ):F)*N*s i) := by
      obtain ⟨ne,ne₁,ne₂,_⟩ := trace_slope_orbit_outside ht out i
      have kill : N • (R+i • T) = 0 := by
        rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
      have nn : R+i • T+T ≠ 0 := fun he => ne₂ (eq_neg_of_add_eq_zero_left he)
      have hk : N • (R+i • T+T) = 0 := by rw [nsmul_add,kill,ht,add_zero]
      exact division_slope_integral (N^2) N _ _ _ _ _ (hx' _ kill ne) (hx T ht nt)
        (hx' _ hk nn) h₂ (jet_slope_sq D E e b law _ _ kill ht ne nt ne₁ ne₂)
    have sum : IsIntegral ℤ (∑ i ∈ Finset.range N, 12*((N^2:ℕ):F)*N*s i) :=
      (integralClosure ℤ F).sum_mem (fun i _ => hs i)
    rw [← Finset.mul_sum,← tel] at sum
    convert sum using 1
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
#print axioms signed_point_integral_fin
end Q484.Height
