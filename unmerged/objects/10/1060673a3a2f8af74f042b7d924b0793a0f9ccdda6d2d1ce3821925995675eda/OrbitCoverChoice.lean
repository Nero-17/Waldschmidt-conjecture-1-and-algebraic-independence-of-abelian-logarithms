import Q484.HeightFull.OrbitCover
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {I K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : N ≠ 0)
local notation "El" => Point (W.baseChange L)


variable [DecidableEq K]

include hexp hinj exactness hn in
theorem orbitDivisionChoice (P : I → W.Point) (v : I → ℂ)
    (hv : ∀ i, exp (v i) = complexPointEmbedding W L (weierstrassBasePoint W L (P i))) :
    ∃ (q : I → El) (hq : ∀ i, N • q i = weierstrassBasePoint W L (P i)),
      (∀ i, exp ((N : ℚ)⁻¹ • v i) = complexPointEmbedding W L (q i)) ∧
      letI := weierstrassKernelAction W L N
      ∀ g : weierstrassKernel W L N, ∀ i, ∀ w : ℤ × ℤ,
      weierstrassKummer W L N (orbitBetti W exp Λ hexp hinj exactness N hn) P q hq g i =
        ((w.1 : ZMod N),(w.2 : ZMod N)) ↔
      complexPointEmbedding W L (g • q i) = exp ((N : ℚ)⁻¹ • (v i + Λ w)) := by
  have hc := complexTorsion_card_of_basis N (periodBasis exp Λ hexp hinj exactness N hn) hn
  let : Finite (killedBy N (Point ((W.baseChange L).baseChange ℂ))) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hn)
  have hd (i : I) : N • exp ((N : ℚ)⁻¹ • v i) =
      complexPointEmbedding W L (weierstrassBasePoint W L (P i)) := by
    rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),one_smul,hv]
  choose q he using fun i => descendDivisionPoint W N _ _ (hd i)
  have hq (i : I) : N • q i = weierstrassBasePoint W L (P i) := by
    apply complexPointEmbedding_injective W L
    rw [map_nsmul,he,hd]
  refine ⟨q,hq,fun i => (he i).symm,?_⟩
  exact fun g i w => orbitKummer_translate W exp Λ hexp hinj exactness N hn
    P q hq g i (v i) (he i).symm w

end
end Q484.Height
