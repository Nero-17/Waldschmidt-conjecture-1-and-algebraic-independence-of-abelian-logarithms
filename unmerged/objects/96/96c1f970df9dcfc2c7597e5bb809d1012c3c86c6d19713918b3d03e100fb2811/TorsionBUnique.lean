import Q484.Crystal.TraceSlopeOrbit
import Q484.Crystal.TraceSlopeOutside
import Q484.Crystal.TraceSlopeTelescope
namespace Q484.Height
open Q484.Crystal
variable {G K L : Type} [AddCommGroup G] [Field K] [Field L] [CharZero L]

theorem torsion_b_unique (b c : G → L) (N : ℕ) (pos : 0 < N)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (same : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      b P + b T - b (P+T) = c P + c T - c (P+T))
    (T : G) (ht : N • T = 0) (nt : T ≠ 0) : b T = c T := by
  obtain ⟨R,hr,out⟩ := trace_slope_outside card T ht nt pos
  have tel := trace_slope_telescope (fun P => b P - c P) R T N (fun _ => 0) ht (by
    intro i _
    obtain ⟨ne,ne₁,ne₂,_⟩ := trace_slope_orbit_outside ht out i
    have kill : N • (R+i • T) = 0 := by
      rw [nsmul_add,← mul_nsmul,Nat.mul_comm i N,mul_nsmul,ht,hr,nsmul_zero,add_zero]
    rw [add_nsmul,one_nsmul,← add_assoc]
    linear_combination -(same _ T kill ht ne nt ne₁ ne₂))
  rw [Finset.sum_const_zero] at tel
  exact sub_eq_zero.mp ((mul_eq_zero.mp tel).resolve_left (Nat.cast_ne_zero.mpr pos.ne'))

theorem torsion_b_map_unique (g : K →+* L) (b : G → L) (β : G → K) (N : ℕ) (pos : 0 < N)
    (card : Nat.card {P : G // N • P = 0} = N^2)
    (m : G → G → K)
    (hb : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      b (P+T) = b P + b T - g (m P T))
    (hβ : ∀ P T, N • P = 0 → N • T = 0 → P ≠ 0 → T ≠ 0 → P ≠ T → P ≠ -T →
      β (P+T) = β P + β T - m P T)
    (T : G) (ht : N • T = 0) (nt : T ≠ 0) : b T = g (β T) := by
  refine torsion_b_unique b (g ∘ β) N pos card ?_ T ht nt
  intro P U hp hu np nu ne nn
  simp only [Function.comp_apply,hb P U hp hu np nu ne nn,hβ P U hp hu np nu ne nn,
    map_sub,map_add,sub_sub_cancel]
#print axioms torsion_b_map_unique
end Q484.Height
