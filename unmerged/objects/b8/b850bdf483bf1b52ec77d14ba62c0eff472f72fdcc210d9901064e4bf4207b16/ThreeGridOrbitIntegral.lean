import Q484.MixedSlots.ThreeGridBeta
namespace Q484.ChartPhysical
open Q484.Crystal
variable {G F : Type} [AddCommGroup G] [Field F] [CharZero F] {N : ℕ}

theorem threeGridOrbitIntegral (pos : 0 < N) (x m : G → F) (b₂ : F)
    (T R : G) (ht : N • T = 0) (nt : T ≠ 0) (hr : N • R = 0)
    (ho : R ∉ AddSubgroup.zmultiples T)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → IsIntegral ℤ ((N:F)^2 * x P))
    (hb : IsIntegral ℤ b₂)
    (eq : ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T →
      m P ^ 2 = (x P + b₂/12) + (x T + b₂/12) + (x (P+T) + b₂/12)) :
    IsIntegral ℤ (2*(N:F)^2*((∑ j ∈ Finset.range N, m (R+j • T))/(N:F))) := by
  have hm (j : ℕ) : IsIntegral ℤ (2*(N:F)*m (R+j • T)) := by
    obtain ⟨np,ne,nn,_⟩ := trace_slope_orbit_outside ht ho j
    have hp : N • (R+j • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm j N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    have hq := hx (R+j • T+T) (by rw [nsmul_add,hp,ht,zero_add])
      (fun h => nn (eq_neg_of_add_eq_zero_left h))
    have hn : IsIntegral ℤ (N:F) := isIntegral_natCast N
    have h4 : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R := ℤ) (B := F) 4)
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [mul_pow,eq _ hp np ne nn]
    convert (h4.mul (((hx _ hp np).add (hx T ht nt)).add hq)).add ((hn.pow 2).mul hb) using 1
    ring
  have hs : IsIntegral ℤ (∑ j ∈ Finset.range N, 2*(N:F)*m (R+j • T)) :=
    (integralClosure ℤ F).sum_mem (fun j _ => hm j)
  rw [← Finset.mul_sum] at hs
  convert hs using 1
  have hn : (N:F) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  field_simp
#print axioms threeGridOrbitIntegral
end Q484.ChartPhysical
