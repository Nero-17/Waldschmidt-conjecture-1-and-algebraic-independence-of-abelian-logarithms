import Q484.HeightFull.OrbitCover
import Q484.HeightFull.OrbitCoverCenterLines
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {I K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : N ≠ 0)
local notation "El" => Point (W.baseChange L)


theorem orbit_column_period {B : Type} [AddCommGroup B] (identify : B ≃+ El) (v : ℤ × ℤ) :
    let β := (centerRestrict N identify).trans (orbitBetti W exp Λ hexp hinj exactness N hn)
    complexPointEmbedding W L (identify (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) =
      exp (Λ v / N) := by
  intro β
  let a := (orbitBetti W exp Λ hexp hinj exactness N hn).symm
    ((v.1 : ZMod N),(v.2 : ZMod N))
  change complexPointEmbedding W L (identify (identify.symm a.val)) = _
  rw [identify.apply_symm_apply,
    (orbitBetti_lift W exp Λ hexp hinj exactness N hn a v).mp
      ((orbitBetti W exp Λ hexp hinj exactness N hn).apply_symm_apply _)]
  rw [Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,div_eq_mul_inv,mul_comm]

end
end Q484.Height
