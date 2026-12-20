import Q484.Signed.CMVeloSignedRegulator
import Q484.Eight3.IsogenySubspace

namespace Q484.Signed
open Q484.Rank Module
open scoped TensorProduct

variable {G H K ι : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]
  [Fintype ι] [DecidableEq ι]

theorem cm_log_injective_mod_torsion (v : H →+ K)
    (ker : ∀ y, v y = 0 → ∃ m : ℕ, 0 < m ∧ m • y = 0) :
    Function.Injective (rationalLift v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, ha, y, hy⟩ := rationalTensor_denominator x
  have e := congrArg (rationalLift v) hy
  rw [map_zsmul, hx, smul_zero, rationalLift_apply] at e
  obtain ⟨m, hm, hmy⟩ := ker y e.symm
  have z := congrArg (rationalTensor H) hmy
  rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℚ] at z
  have yz := (smul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  rw [yz, ← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (Int.cast_ne_zero.mpr ha)

theorem cm_actual_iso_subspace (u : G →+ K) (v : H →+ K) (f f' : G →+ H)
    (ker : ∀ y, v y = 0 → ∃ m : ℕ, 0 < m ∧ m • y = 0)
    (l l' : ℚ) (hl : l ≠ 0) (hl' : l' ≠ 0)
    (scale : ∀ x, v (f x) = (l : K) * u x)
    (scale' : ∀ x, v (f' x) = (l' : K) * u x)
    (P : ι → G) (b : Basis ι ℚ (ℚ ⊗[ℤ] G))
    (hb : ∀ i, b i = rationalTensor G (P i))
    (U : Submodule ℚ (ℚ ⊗[ℤ] G)) :
    U.map (f.toIntLinearMap.baseChange ℚ) = U.map (f'.toIntLinearMap.baseChange ℚ) := by
  have e : f'.toIntLinearMap.baseChange ℚ = (l' / l) • f.toIntLinearMap.baseChange ℚ := by
    apply b.ext
    intro i
    rw [hb, LinearMap.smul_apply]
    change rationalTensor H (f' (P i)) = (l' / l) • rationalTensor H (f (P i))
    apply cm_log_injective_mod_torsion v ker
    rw [map_smul, rationalLift_apply, rationalLift_apply, scale, scale',
      Rat.smul_def, Rat.cast_div, ← mul_assoc,
      div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hl)]
  exact cm_isogeny_subspace _ _ (div_ne_zero hl' hl) (fun x => DFunLike.congr_fun e x) U


theorem cm_actual_iso_regulator (u : G →+ K) (v : H →+ K) (f : G →+ H)
    (h : G → K) (g : H → K) (l : ℚ) (μ n : K)
    (hl : l ≠ 0) (ker : ∀ y, v y = 0 → ∃ m : ℕ, 0 < m ∧ m • y = 0)
    (pull : ∀ P, v (f P) = l*u P ∧ g (f P) = n*h P + l*μ*(u P)^2)
    (gp : ∀ x y, g (x+y) + g (x-y) = 2*g x + 2*g y)
    (dual : H →+ G) (d : ℕ) (hd : 0 < d)
    (df : ∀ x, dual (f x) = d • x) (fd : ∀ y, f (dual y) = d • y)
    (P : ι → G) (Q : ι → H)
    (b : Basis ι ℚ (ℚ ⊗[ℤ] G)) (b' : Basis ι ℚ (ℚ ⊗[ℤ] H))
    (hb : ∀ i, b i = rationalTensor G (P i)) (hb' : ∀ i, b' i = rationalTensor H (Q i))
    {A B C D Ai Bi Ci Di ν : K} (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![(l : K), μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![(l : K), μ; 0, ν]) :
    (∀ (f' : G →+ H) (l' : ℚ), l' ≠ 0 → (∀ x, v (f' x) = (l' : K) * u x) →
      ∀ U : Submodule ℚ (ℚ ⊗[ℤ] G),
        U.map (f.toIntLinearMap.baseChange ℚ) = U.map (f'.toIntLinearMap.baseChange ℚ)) ∧
    ∃ r : ℚ, r ≠ 0 ∧ ∀ a b : K,
      (r : K)^2 * (Matrix.of (fun i j => cmVeloForm g v (signedSlope A B a b) (Q i) (Q j))).det =
        n ^ Fintype.card ι *
          (Matrix.of (fun i j => cmVeloForm h u (signedSlope Ai Bi a b) (P i) (P j))).det := by
  refine ⟨fun f' l' hl' scale' U => cm_actual_iso_subspace u v f f' ker l l' hl hl'
    (fun x => (pull x).1) scale' P b hb U, ?_⟩
  exact cm_velo_signed_regulator u v f h g (l : K) μ n pull gp dual d hd df fd P Q b b' hb hb'
    hc hB hBi hf

end Q484.Signed
