import Q484.HeightComplex.MarkedFixedBetti
import Q484.HeightFull.OrbitCoverCenterLines
namespace Q484.HeightFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) [NeZero N] (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    {I Z Z₀ B U : Type} [LinearOrder I] [Fintype I]
    [AddCommGroup Z] [AddCommGroup Z₀] [AddCommGroup B] [AddCommGroup U]

theorem rankStopBetti
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (base : Z →+ (I → B)) (r₀ : Z →+ Z₀)
    (e : killedBy N Z ≃+ killedBy N Z₀) (he : ∀ z, e z = torsionProjection N r₀ z)
    (tower : Z₀ →+ U) (p : U →+ (I → Point (W.baseChange L)))
    (emb : B → Point ((W.baseChange L).baseChange ℂ))
    (hbase : ∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val)
    (hβ : ∀ v : ℤ × ℤ, emb (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      exp (Λ v / (N : ℂ)))
    (compat : ∀ z i, complexPointEmbedding W L (p (tower (r₀ z)) i) = emb (base z i)) :
    ∀ z, ((e.symm.trans basis) z).1 = coordinateKilledBy N I
      (algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha)
      (torsionProjection N p (torsionProjection N tower z)) := by
  intro z
  have first := markedFixedBetti W L exp Λ hexp hinj exactness N ha basis β base
    (tower.comp r₀) p emb hbase hβ compat (e.symm z)
  have eq : torsionProjection N r₀ (e.symm z) = z := (he _).symm.trans (e.apply_symm_apply z)
  change (basis (e.symm z)).1 = coordinateKilledBy N I _
    (torsionProjection N p (torsionProjection N tower (torsionProjection N r₀ (e.symm z)))) at first
  rw [eq] at first
  exact first

theorem rankStopPureBetti
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (tower : B →+ U) (identify : U ≃+ Point (W.baseChange L))
    (emb : B → Point ((W.baseChange L).baseChange ℂ))
    (hβ : ∀ v : ℤ × ℤ, emb (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      exp (Λ v / (N : ℂ)))
    (compat : ∀ z, complexPointEmbedding W L (identify (tower z)) = emb z) :
    ∀ z, β z = algebraicBettiBasis W L exp Λ hexp hinj exactness N (NeZero.ne N) ha
      (centerRestrict N identify (torsionProjection N tower z)) := by
  intro z
  let v : ℤ × ℤ := ((β z).1.val,(β z).2.val)
  have hv : ((v.1 : ZMod N),(v.2 : ZMod N)) = β z := by simp [v]
  have ht : centerRestrict N identify (torsionProjection N tower z) =
      algebraicPeriod W L exp Λ hexp hinj exactness N (NeZero.ne N) ha v := by
    apply Subtype.ext
    apply complexPointEmbedding_injective W L
    rw [algebraicPeriod_complex]
    change complexPointEmbedding W L (identify (tower z.val)) = _
    have e := hβ v
    rw [hv,β.symm_apply_apply] at e
    rw [compat,e,Rat.smul_def,Rat.cast_inv,Rat.cast_natCast,div_eq_inv_mul]
  rw [ht,algebraicBettiBasis,bettiBasis_apply,hv]

#print axioms rankStopBetti
#print axioms rankStopPureBetti
end Q484.HeightFull
