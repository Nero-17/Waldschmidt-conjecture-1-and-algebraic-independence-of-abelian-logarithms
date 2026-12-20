import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeTelescope
namespace Q484.ChartPhysical
open Q484.Crystal
variable {G F : Type} [AddCommGroup G] [Field F] {N : ℕ}

theorem threeGridBeta (card : Nat.card {P : G // N • P = 0} = N^2)
    (pos : 0 < N) (X Y : G → F) (T : G) (ht : N • T = 0) (nt : T ≠ 0) :
    ∃ R : G, N • R = 0 ∧ R ∉ AddSubgroup.zmultiples T ∧
      ∀ (φ : F →+* ℂ) (b : G → ℂ),
      (∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T →
        b (P+T) = b P + b T - (φ (Y P)-φ (Y T))/(2*(φ (X P)-φ (X T)))) →
      φ ((∑ j ∈ Finset.range N,
        (Y (R+j • T)-Y T)/(2*(X (R+j • T)-X T))) / (N : F)) = b T := by
  obtain ⟨R,hr,ho⟩ := trace_slope_outside card T ht nt pos
  refine ⟨R,hr,ho,?_⟩
  intro φ b hb
  have h := trace_slope_telescope b R T N
    (fun j => (φ (Y (R+j • T))-φ (Y T))/(2*(φ (X (R+j • T))-φ (X T)))) ht (by
      intro j _
      obtain ⟨h₀,h₁,h₂,_⟩ := trace_slope_orbit_outside ht ho j
      have hk : N • (R+j • T) = 0 := by
        rw [nsmul_add,← mul_nsmul,Nat.mul_comm j N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
      rw [add_nsmul,one_nsmul,← add_assoc]
      exact hb _ hk h₀ h₁ h₂)
  simp only [map_div₀,map_sum,map_sub,map_mul,map_ofNat,map_natCast]
  rw [← h,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]

#print axioms threeGridBeta
end Q484.ChartPhysical
