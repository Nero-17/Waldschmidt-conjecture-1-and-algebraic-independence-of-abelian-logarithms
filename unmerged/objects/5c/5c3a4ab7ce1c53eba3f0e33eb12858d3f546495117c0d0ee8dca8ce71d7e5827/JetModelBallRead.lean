import Q484.CrystalFull.JetModelFivePath
import Q484.CrystalFull.JetModelSeriesEval
import Q484.CrystalFull.JetShiftShortEndpoint
import Q484.Crystal.TraceTransportRamified
namespace Q484.CrystalFull
open Q484.Crystal PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
local notation "O" => traceTransportBall K
set_option maxHeartbeats 2200000

theorem jetModelBallRead (H H' : WeierstrassCurve O) (u : O) (hu : ‖(u:K)‖ < 1)
    (d : Fin 5 → O) (diff : ∀ j, jetModelCoeffs H' j - jetModelCoeffs H j = u * d j) :
    let i := (traceTransportBall K).subtype
    let J := jetModelFive (jetModelCoeffs H) d
    let b := Polynomial.aeval (X : PowerSeries O) J.b₂
    let c := jetLongSeries i b
    constantCoeff c = i H.b₂ / 12 ∧
    ∃ hc : c ∈ jetConvergent (u:K), jetAt (u:K) ⟨c,hc⟩ = i H'.b₂ / 12 := by
  intro i J b c
  have hi : ∀ x, ‖i x‖ ≤ 1 := fun x => x.property
  have start : J.map (Polynomial.evalRingHom 0) = H := by
    rw [show J = jetModelFive (jetModelCoeffs H) d from rfl,jetModelFive_center]
    rfl
  have last : J.map (Polynomial.evalRingHom u) = H' := by
    have eq (j : Fin 5) : jetModelCoeffs H j + u * d j = jetModelCoeffs H' j := by
      rw [← diff]; abel
    ext1 <;> simp only [J,jetModelFive,WeierstrassCurve.map,Polynomial.coe_evalRingHom,
      Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
    · exact eq 0
    · exact eq 1
    · exact eq 2
    · exact eq 3
    · exact eq 4
  have read (t : O) (E : WeierstrassCurve O) (h : J.map (Polynomial.evalRingHom t) = E) :
      (J.b₂.map i).eval (i t) = i E.b₂ := by
    rw [← h,WeierstrassCurve.map_b₂,Polynomial.coe_evalRingHom,Polynomial.eval_map_apply]
  constructor
  · rw [show c = jetLongSeries i b from rfl,jetLong_constant]
    have he := DFunLike.congr_fun (jetModelSeriesEval_center i) J.b₂
    change i (constantCoeff b) = (J.b₂.map i).eval 0 at he
    rw [he,← map_zero i,read 0 H start]
  have conv : c ∈ jetConvergent (u:K) := by
    apply jetShiftConvergent (u:K) hu _ (q:=‖(12:K)⁻¹‖)
    intro n
    have bound := jetLong_bound i hi zero_lt_one le_rfl b n
    rw [one_pow,mul_one] at bound
    exact bound.trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  obtain ⟨e,hx,hs,ev⟩ := jetLong_values i hi (u:K) hu
  have he := DFunLike.congr_fun (jetModelSeriesEval i (u:K) e hx hs) J.b₂
  change e b = (J.b₂.map i).eval (i u) at he
  refine ⟨conv,?_⟩
  rw [jetAt_apply]
  exact (ev b).trans (congrArg (fun z : K => z / 12) (he.trans (read u H' last)))
#print axioms jetModelBallRead
end Q484.CrystalFull
