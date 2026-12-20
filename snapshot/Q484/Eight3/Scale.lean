import Q484.Signed.CMVeloSlope
import Q484.Height.BernardiRegular
import Q484.Height.BernardiUniqueGlobal

namespace Q484.Signed
open Q484.Height

variable {K G : Type*} [Field K] [CharZero K] [AddCommGroup G]

theorem iso_global_of_small (H h : G → K) (z : G →+ K) (n l μ C : K)
    (hH : ∀ P Q, H (P+Q) + H (P-Q) = 2*H P + 2*H Q)
    (hh : ∀ P Q, h (P+Q) + h (P-Q) = 2*h P + 2*h Q)
    (small : G → Prop)
    (cover : ∀ P, ∃ m : ℕ, m ≠ 0 ∧
      (m • P = 0 ∨ (small (m • P) ∧ small ((2 : ℕ) • (m • P)))))
    (localFormula : ∀ P, small P → H P = n * h P + l * μ * z P ^ 2 + C) :
    ∀ P, H P = n * h P + l * μ * z P ^ 2 := by
  intro P
  obtain ⟨m, hm, hs⟩ := cover P
  apply iso_height_scale (Nat.cast_ne_zero.mpr hm : (m : K) ≠ 0)
  rw [← bernardi_quad_nsmul H hH P m, ← bernardi_quad_nsmul h hh P m,
    ← nsmul_eq_mul, ← map_nsmul]
  rcases hs with e | ⟨hp, hd⟩
  · have eH : H 0 = 0 := by simpa using bernardi_quad_nsmul H hH P 0
    have eh : h 0 = 0 := by simpa using bernardi_quad_nsmul h hh P 0
    simp [e, eH, eh]
  · refine (iso_height_constant (localFormula _ hp) ?_).2
    have d := localFormula _ hd
    rw [bernardi_quad_nsmul H hH, bernardi_quad_nsmul h hh, map_nsmul,
      nsmul_eq_mul] at d
    norm_num at d
    simpa only [map_nsmul, nsmul_eq_mul] using d

theorem iso_signed_of_frobenius {l μ ν n A B C D Ai Bi Ci Di : K}
    (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![l, μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![l, μ; 0, ν])
    (u v : K) {H h x y : K} (height : H = n*h + l*μ*x*y) :
    H + signedSlope A B u v * (l*x) * (l*y) =
      n * (h + signedSlope Ai Bi u v * x * y) :=
  iso_signed_pullback height (cm_velo_slope hc hB hBi hf u v)

end Q484.Signed


#print axioms Q484.Signed.iso_global_of_small

#print axioms Q484.Signed.iso_signed_of_frobenius
