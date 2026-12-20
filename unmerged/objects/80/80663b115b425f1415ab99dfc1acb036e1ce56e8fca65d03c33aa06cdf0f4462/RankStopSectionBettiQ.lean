import Q484.Height.PeriodReduction
import Q484.Height.PureTorsion
import Q484.Height.MarkedKummer
namespace Q484.Height
open WeierstrassCurve.Affine
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
theorem rankStopSectionBettiQ {K L I E : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [LinearOrder I] [AddCommGroup E]
    (W : WeierstrassCurve.Affine K) (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (Λ : ℤ × ℤ →+ ℂ) (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) (hn : N ≠ 0) (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (π : E →+ (I → Point (W.baseChange L)))
    (P Q : E) (hQ : N • Q = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (row : ∀ v, (basis v).1 = coordinateKilledBy N I
      (algebraicBettiBasis W L exp Λ hexp hinj exactness N hn ha) (torsionProjection N π v))
    (z : I → ℂ) (hz : ∀ i, exp (z i) = complexPointEmbedding W L (π P i)) :
    ∃ a : I → ZMod N × ZMod N, ∀ b : PairIndex I → ZMod N,
      let Q' := Q + (basis.symm (a,b)).val
      N • Q' = P ∧ ∀ i, complexPointEmbedding W L (π Q' i) = exp (z i / N) := by
  let diff (i : I) : killedBy N (Point ((W.baseChange L).baseChange ℂ)) :=
    ⟨exp (z i / N) - complexPointEmbedding W L (π Q i), by
      change N • (_ - _) = 0
      rw [nsmul_sub,← map_nsmul,← map_nsmul,show N • π Q i = (N • π Q) i from rfl,← map_nsmul,hQ,
        nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn),hz,sub_self]⟩
  let e := algebraicPeriodEquiv W L exp Λ hexp hinj exactness N hn ha
  let β := algebraicBettiBasis W L exp Λ hexp hinj exactness N hn ha
  let a := fun i => β (e.symm (diff i))
  refine ⟨a, ?_⟩
  intro b Q'
  let v := basis.symm (a,b)
  refine ⟨by change N • (Q + v.val) = P; rw [smul_add,hQ,v.property,add_zero], ?_⟩
  intro i
  have hv := row v
  rw [show basis v = (a,b) from basis.apply_symm_apply _] at hv
  have hi := congrFun hv i
  have he : π v.val i = (e.symm (diff i)).val :=
    congrArg Subtype.val (β.injective hi.symm)
  change complexPointEmbedding W L (π (Q + v.val) i) = _
  rw [map_add,Pi.add_apply,map_add,he]
  have hh : complexPointEmbedding W L (e.symm (diff i)).val = (diff i).val :=
    congrArg Subtype.val (e.apply_symm_apply (diff i))
  rw [hh]
  dsimp only [diff]
  abel
#print axioms rankStopSectionBettiQ
end Q484.Height


