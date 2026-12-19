import Q484.HeightFull.ChosenSignedPointEnvelope
import Q484.HeightFull.ShortIntegralModels
import Q484.HeightFull.OrbitRealizations

namespace Q484.Signed.Direct
open Q484.HeightFull Q484.Crystal NumberField

theorem signed_torsion_x_integral {F : Type} [Field F] [NumberField F] [DecidableEq F]
    (E : WeierstrassCurve F)
    (h1 : IsIntegral ℤ E.a₁) (h2 : IsIntegral ℤ E.a₂)
    (h3 : IsIntegral ℤ E.a₃) (h4 : IsIntegral ℤ E.a₄) (h6 : IsIntegral ℤ E.a₆)
    (N : ℕ) (hn : 0 < N) (P : E.toAffine.Point) (ht : N • P = 0) (nz : P ≠ 0) :
    IsIntegral ℤ ((N:F)^2 * affineCoords E.toAffine P false) := by
  classical
  obtain ⟨L,inst,ultra,zero,σ,hσ⟩ := orbitRealizations F
  have bound (v : FinitePlace F) (x : F) (hx : IsIntegral ℤ x) : ‖σ v x‖ ≤ 1 := by
    rw [hσ, ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F v.maximalIdeal (⟨x,hx⟩ : 𝓞 F)
  have hh := signed_torsion_x_all_places L (fun v => (E.map (σ v)).toAffine)
    (fun v => bound v _ h1) (fun v => bound v _ h2) (fun v => bound v _ h3)
    (fun v => bound v _ h4) (fun v => bound v _ h6)
    (fun v => integralPointMap E (σ v)) (fun v => integralPointMap_inj E (σ v))
    1 N hn (fun Q => affineCoords E.toAffine Q false)
    (fun v Q _ => by rw [integralPointMap_coords,hσ,Nat.cast_one,map_one,inv_one,one_pow,one_mul])
    (fun v n => by rw [← hσ,map_natCast]) P ht nz
  simpa only [one_mul] using hh

#print axioms signed_torsion_x_integral
end Q484.Signed.Direct
