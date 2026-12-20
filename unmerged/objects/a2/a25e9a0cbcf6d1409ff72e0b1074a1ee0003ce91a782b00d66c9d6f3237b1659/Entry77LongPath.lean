import Q484.Katz.Entry77LongSlope
import Q484.Katz.Entry77Small
import Q484.CrystalFull.JetModelBall

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Polynomial WeierstrassCurve Filter Topology IsLocalRing
set_option maxHeartbeats 1600000

private theorem longCoeffsMap {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (H : WeierstrassCurve R) :
    f ∘ jetModelCoeffs H = jetModelCoeffs (H.map f) := by
  funext j
  fin_cases j <;> rfl

private theorem longCoeffsExt {R : Type*} [CommRing R] (H H' : WeierstrassCurve R)
    (h : ∀ j, jetModelCoeffs H j = jetModelCoeffs H' j) : H = H' := by
  ext1
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 3
  · exact h 4

theorem entry77LongPath {K : Type} [NormedField K] [IsUltrametricDist K]
    (p c : K) (hp : p ≠ 0) (hp1 : ‖p‖ < 1)
    (H : WeierstrassCurve (traceTransportBall K)) (v : VariableChange K)
    (h : H.map (traceTransportBall K).subtype = v • legendreShiftModel c) :
    ∃ n : ℕ, ∃ d : Fin 5 → traceTransportBall K,
      (jetModelFive (jetModelCoeffs H) d).map (Polynomial.mapRingHom (traceTransportBall K).subtype) =
        v.map Polynomial.C • legendreShiftModel (C c + C (p^n) * X) ∧
      ∀ᶠ t in 𝓝 c, ∃ u : traceTransportBall K, ‖(u:K)‖ < 1 ∧ c+p^n*(u:K) = t ∧
        ∃ H' : WeierstrassCurve (traceTransportBall K),
          H'.map (traceTransportBall K).subtype = v • legendreShiftModel t ∧
          (∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j) ∧
          H'.map (residue _) = H.map (residue _) := by
  obtain ⟨n,d,hd,small⟩ := entry77Small p c hp hp1 (entry77Slope v)
  have hd' : (traceTransportBall K).subtype ∘ d = fun j => p^n * entry77Slope v j :=
    funext hd
  refine ⟨n,d,?_,?_⟩
  · rw [jetModelFive_map,longCoeffsMap,h,hd',entry77LongSlope]
  filter_upwards [small] with t ht
  obtain ⟨u,hu,he⟩ := ht
  let a := fun j => jetModelCoeffs H j + u*d j
  let H' : WeierstrassCurve (traceTransportBall K) := ⟨a 0,a 1,a 2,a 3,a 4⟩
  have ha (j) : jetModelCoeffs H' j = jetModelCoeffs H j + u*d j := by
    fin_cases j <;> rfl
  refine ⟨u,hu,he,H',?_,ha,?_⟩
  · apply longCoeffsExt
    intro j
    rw [← longCoeffsMap,Function.comp_apply,ha,map_add,map_mul,
      show (traceTransportBall K).subtype (d j) = _ from hd j]
    have hc := congrFun (longCoeffsMap (traceTransportBall K).subtype H) j
    rw [Function.comp_apply,h] at hc
    rw [hc]
    have diff := entry77LongDiff v c t j
    change _ + (u : K) * (p^n * entry77Slope v j) = _
    rw [← he] at diff ⊢
    linear_combination -diff
  · apply longCoeffsExt
    intro j
    rw [← longCoeffsMap,← longCoeffsMap,Function.comp_apply,Function.comp_apply,ha,
      map_add,map_mul,(jetModelBall_residue_zero_iff u).mpr hu,zero_mul,add_zero]

#print axioms entry77LongPath
end Q484.Katz
