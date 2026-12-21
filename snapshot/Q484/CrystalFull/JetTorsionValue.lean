import Q484.Crystal.TraceSlopeTelescope
import Q484.CrystalFull.JetEndpointRing
namespace Q484.CrystalFull
open Q484.Crystal
variable {G R K : Type*} [AddCommGroup G] [CommRing R] [Field K] [CharZero K]

/-- The chord identity is cleared of denominators before evaluation.
The receiving coordinates only need to separate the chosen finite orbit. -/
theorem jetTorsionValue (φ : R →+* K) (N : ℕ) (hn : 0 < N)
    (S T : G) (ht : N • T = 0)
    (x y b : G → R) (B : G → K)
    (sep : ∀ j < N, φ (x (S+j • T)) ≠ φ (x T))
    (source : ∀ j < N, let P := S+j • T
      (b P+b T-b (P+T)) * (2*(x P-x T)) = y P-y T)
    (target : ∀ j < N, let P := S+j • T
      B (P+T) = B P+B T-(φ (y P)-φ (y T))/(2*(φ (x P)-φ (x T)))) :
    φ (b T) = B T := by
  let m (j : ℕ) := (φ (y (S+j • T))-φ (y T))/(2*(φ (x (S+j • T))-φ (x T)))
  have step (j : ℕ) (hj : j < N) :
      (φ ∘ b) (S+(j+1) • T) = (φ ∘ b) (S+j • T)+(φ ∘ b) T-m j := by
    have h := congrArg φ (source j hj)
    simp only [map_mul,map_add,map_sub,map_ofNat] at h
    have e : φ (b (S+j • T))+φ (b T)-φ (b (S+j • T+T)) = m j :=
      (eq_div_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (sep j hj)))).mpr h
    simp only [Function.comp_apply,add_smul,one_smul,← add_assoc]
    linear_combination -e
  have step' (j : ℕ) (hj : j < N) :
      B (S+(j+1) • T) = B (S+j • T)+B T-m j := by
    rw [add_smul,one_smul,← add_assoc]
    exact target j hj
  have eq := (trace_slope_telescope_nsmul (φ ∘ b) S T N m ht step).trans
    (trace_slope_telescope_nsmul B S T N m ht step').symm
  rw [nsmul_eq_mul,nsmul_eq_mul] at eq
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') eq

end Q484.CrystalFull
