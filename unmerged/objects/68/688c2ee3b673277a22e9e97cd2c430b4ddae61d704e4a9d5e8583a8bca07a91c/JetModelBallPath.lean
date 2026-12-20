import Q484.CrystalFull.JetModelBallRead
import Q484.CrystalFull.TransportShort
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {K S : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K] [CommRing S]
local notation "O" => traceTransportBall K
set_option maxHeartbeats 2200000

theorem jetModelBallPath (H H' : WeierstrassCurve O) (u : O) (hu : ‖(u:K)‖ < 1)
    (d : Fin 5 → O) (diff : ∀ j, jetModelCoeffs H' j - jetModelCoeffs H j = u * d j)
    (f : S →+* K) (L : WeierstrassCurve S)
    (close : ∀ j, ‖(traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j)‖ < 1) :
    let i := (traceTransportBall K).subtype
    let a := fun j => i (jetModelCoeffs H j) - f (jetModelCoeffs L j)
    let v := fun j => i (d j)
    let b₂ := Polynomial.aeval (X : PowerSeries O) (jetModelFive (jetModelCoeffs H) d).b₂
    let c := jetLongSeries i b₂
    (a + (u:K) • v = fun j => i (jetModelCoeffs H' j) - f (jetModelCoeffs L j)) ∧
    (∀ j, ‖i (jetModelCoeffs H' j) - f (jetModelCoeffs L j)‖ < 1) ∧
    constantCoeff c = -transportShortEntry H ∧
    ∃ hc : c ∈ jetConvergent (u:K), jetAt (u:K) ⟨c,hc⟩ = -transportShortEntry H' := by
  intro i a v b₂ c
  have he (j : Fin 5) : a j + (u:K) * v j =
      i (jetModelCoeffs H' j) - f (jetModelCoeffs L j) := by
    have h := congrArg i (diff j)
    rw [map_sub,map_mul] at h
    change i (jetModelCoeffs H j) - f (jetModelCoeffs L j) + i u * i (d j) = _
    rw [← h]
    abel
  have gauge (E : WeierstrassCurve O) : i E.b₂ / 12 = -transportShortEntry E := by
    rw [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat,transportShortEntry,neg_div,neg_neg]
    rfl
  obtain ⟨init,hc,last⟩ := jetModelBallRead H H' u hu d diff
  refine ⟨funext he,?_,init.trans (gauge H),hc,last.trans (gauge H')⟩
  intro j
  rw [← he j]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (close j) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (show ‖v j‖ ≤ 1 from (d j).property)).trans_lt hu

#print axioms jetModelBallPath
end Q484.CrystalFull
