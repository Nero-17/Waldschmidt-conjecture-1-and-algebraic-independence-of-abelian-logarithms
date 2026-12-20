import Q484.CrystalFull.JetModelInterpolate
namespace Q484.CrystalFull
open Q484.Crystal
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jetModelBallShift (H H' : WeierstrassCurve (traceTransportBall K))
    (close : ∀ j, ‖(jetModelCoeffs (S:=traceTransportBall K) H' j : K) - (jetModelCoeffs (S:=traceTransportBall K) H j : K)‖ < 1)
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1) :
    ∃ (u : traceTransportBall K) (d : Fin 5 → traceTransportBall K),
      0 < ‖(u:K)‖ ∧ ‖(u:K)‖ < 1 ∧ ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j := by
  have coeff (E : WeierstrassCurve (traceTransportBall K)) (j : Fin 5) :
      RingHom.id K (jetModelCoeffs (E.map (traceTransportBall K).subtype) j) =
        (jetModelCoeffs (S:=traceTransportBall K) E j : K) := by fin_cases j <;> rfl
  obtain ⟨u,hu,hsu,hd⟩ := jetModelInterpolate_parameter (RingHom.id K)
    (H.map (traceTransportBall K).subtype) (H'.map (traceTransportBall K).subtype)
    (by intro j; rw [coeff,coeff]; exact close j) p hp hs
  have pos := norm_pos_iff.mpr hu
  have h (j : Fin 5) : ‖((jetModelCoeffs (S:=traceTransportBall K) H' j : K) - (jetModelCoeffs (S:=traceTransportBall K) H j : K))/u‖ ≤ 1 := by
    rw [norm_div,div_le_one pos]
    have b := hd j
    rw [coeff,coeff] at b
    exact b
  refine ⟨⟨u,show ‖u‖ ≤ 1 from hsu.le⟩,fun j => ⟨_,h j⟩,pos,hsu,fun j => Subtype.ext ?_⟩
  change (jetModelCoeffs (S:=traceTransportBall K) H' j : K) = (jetModelCoeffs (S:=traceTransportBall K) H j : K) +
    u * (((jetModelCoeffs (S:=traceTransportBall K) H' j : K) - (jetModelCoeffs (S:=traceTransportBall K) H j : K))/u)
  rw [mul_div_cancel₀ _ hu,add_comm,sub_add_cancel]

theorem jetModelBallShift_reduction {k : Type*} [CommRing k]
    (ρ : traceTransportBall K →+* k)
    (small : ∀ z, ρ z = 0 → ‖(z:K)‖ < 1)
    (H H' : WeierstrassCurve (traceTransportBall K)) (he : H.map ρ = H'.map ρ)
    (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1) :
    ∃ (u : traceTransportBall K) (d : Fin 5 → traceTransportBall K),
      0 < ‖(u:K)‖ ∧ ‖(u:K)‖ < 1 ∧ ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j := by
  refine jetModelBallShift H H' (fun j => small (jetModelCoeffs H' j - jetModelCoeffs H j) ?_) p hp hs
  have coeff (E : WeierstrassCurve (traceTransportBall K)) (i : Fin 5) :
      ρ (jetModelCoeffs E i) = jetModelCoeffs (E.map ρ) i := by fin_cases i <;> rfl
  rw [map_sub,coeff,coeff,he,sub_self]

#print axioms jetModelBallShift
#print axioms jetModelBallShift_reduction
end Q484.CrystalFull
