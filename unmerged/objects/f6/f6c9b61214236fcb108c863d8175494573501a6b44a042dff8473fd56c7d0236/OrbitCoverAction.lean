import Q484.HeightFull.OrbitCoverChoice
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

theorem orbitAffine_translate (P : W.Point) (q : El)
    (hq : N • q = weierstrassBasePoint W L P)
    (g : L ≃ₐ[K] L) (v : ℂ)
    (hv : exp ((N : ℚ)⁻¹ • v) = complexPointEmbedding W L q)
    (D : killedBy N El) (w : ℤ × ℤ) :
    letI := weierstrassAction W L
    let β := orbitBetti W exp Λ hexp hinj exactness N hn
    let A := divisionCocycle N _ D.val D.property (fun g : L ≃ₐ[K] L => smul_zero g) g + D
    β (divisionCocycle N _ q hq (weierstrassBasePoint_fixed W L P) g) + β A =
      ((w.1 : ZMod N),(w.2 : ZMod N)) ↔
    complexPointEmbedding W L (g • (q + D.val)) = exp ((N : ℚ)⁻¹ • (v + Λ w)) := by
  letI := weierstrassAction W L
  intro β A
  let c := divisionCocycle N _ q hq (weierstrassBasePoint_fixed W L P) g
  have hA : A.val = g • D.val := by
    change g • D.val - D.val + D.val = _
    exact sub_add_cancel _ _
  have h : q + (c + A).val = g • (q + D.val) := by
    change q + (g • q - q + A.val) = _
    rw [hA,smul_add]
    abel
  rw [← map_add]
  exact (orbitBetti_translate W exp Λ hexp hinj exactness N hn q (c+A) v hv w).trans
    (by rw [h])

end
end Q484.Height
