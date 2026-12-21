import Q484.HeightFull.MarkedBasisProjection
import Q484.Height.PeriodReduction

namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 900000

theorem markedFixedBetti {K : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) [NeZero N] (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    {I Z B U : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup Z] [AddCommGroup B] [AddCommGroup U]
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : Z →+ (I → B)) (tower : Z →+ U) (p : U →+ (I → Point (W.baseChange L)))
    (emb : B → Point ((W.baseChange L).baseChange ℂ))
    (hbase : ∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val)
    (hβ : ∀ v : ℤ × ℤ, emb (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      exp (Λ v / (N : ℂ)))
    (compat : ∀ z i, complexPointEmbedding W L (p (tower z) i) = emb (base z i)) :
    ∀ z, (basis z).1 = coordinateKilledBy N I
      (algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha)
      (torsionProjection N p (torsionProjection N tower z)) := by
  intro z
  funext i
  let v : ℤ × ℤ := (((basis z).1 i).1.val, ((basis z).1 i).2.val)
  have hv : ((v.1 : ZMod N),(v.2 : ZMod N)) = (basis z).1 i := by simp [v]
  let y := torsionProjection N p (torsionProjection N tower z)
  let t : killedBy N (Point (W.baseChange L)) := ⟨y.val i,
    congrFun (show N • y.val = 0 from y.property) i⟩
  have hrow := hbase (basis z) i
  rw [basis.symm_apply_apply] at hrow
  have ht : t = algebraicPeriod W L exp Λ hexp hinj exactness N (NeZero.ne N) ha v := by
    apply Subtype.ext
    apply complexPointEmbedding_injective W L
    rw [algebraicPeriod_complex]
    change complexPointEmbedding W L (p (tower z.val) i) = _
    rw [compat,hrow,← hv,hβ,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul]
  change (basis z).1 i = algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha t
  rw [ht,algebraicBettiBasis,bettiBasis_apply,hv]

#print axioms markedFixedBetti
end Q484.HeightFull
