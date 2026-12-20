import Q484.SingleCrystal.ChainRootFixed
import Q484.SingleCrystal.WindowBettiPeriod

namespace Q484.JointCrystal
open Q484.Height Q484.Division Q484.Geometry Q484.Readout WeierstrassCurve.Affine
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

theorem chainRootBettiSupply {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    [IsGalois K L] [IsAlgClosed L] [CharZero L] [Algebra L ℂ]
    {G I : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
    (M : IntermediateField K L) [Algebra M ℂ] [tower : IsScalarTower (↥M) L ℂ]
    [DecidableEq M] [DecidableEq L] (N : ℕ) [NeZero N] (Q : G)
    (h : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (W : WeierstrassCurve.Affine K) (d : CurveBetti W L)
    (U : I → ℂ →+ Point ((W.baseChange M).baseChange ℂ))
    (um : ∀ i x, U i x = bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower) (d.exp x)) :
    let u := (bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower)).toAddMonoidHom.comp d.exp
    let log := fun a => Function.invFun u (complexPointEmbedding W M a)
    (∃ root : ZMod N ≃+ killedBy N (Additive Mˣ),
      algebraMap M ℂ ((root 1).val.toMul : M) = Complex.exp (2 * Real.pi * Complex.I / N)) ∧
    (∀ i, U i = u) ∧
    (∀ v, u (d.Λ v / N) = bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower) (d.exp (d.Λ v / N))) ∧
    (∀ a, u (log a) = complexPointEmbedding W M a) ∧
    (∀ x, u x = 0 ↔ ∃ v, d.Λ v = x) ∧ Function.Surjective u := by
  intro u log
  have onto : Function.Surjective u :=
    (bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower)).surjective.comp d.hexp
  refine ⟨chainRootFixed M N Q h (fun z => by
      letI := tower
      exact IsScalarTower.algebraMap_apply M L ℂ z),
    fun i => AddMonoidHom.ext (um i), fun _ => rfl, fun _ => Function.rightInverse_invFun onto _,
    ?_, onto⟩
  intro x
  change bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower) (d.exp x) = 0 ↔ _
  rw [map_eq_zero_iff _ (bettiPointCast (@bettiComplexEq K _ W M L _ _ _ _ _ _ _ _ tower)).injective, d.exactness]

#print axioms chainRootBettiSupply
end Q484.JointCrystal


