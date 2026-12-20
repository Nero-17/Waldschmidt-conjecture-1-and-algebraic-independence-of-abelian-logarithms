import Q484.Katz.Entry77JetPointActual
import Q484.Katz.Entry77JetTargetCoeff
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {L F K U : Type} [Field L] [Field F] [NormedField K] [CharZero K]
    [Algebra L F] {d : ℕ}
    (σ : F →+* K) (φ : L →+* K) (compat : σ.comp (algebraMap L F) = φ)
    (v w : Values (F:=F) Entry77Labels)
    (g₂ g₂' : Entry77Axes → L) (a : Fin d → Frame Entry77Labels L)
    (B : Matrix (Fin 2) (Fin 2) K)
include compat in
theorem entry77JetPair {ok : Prop} (h : ok) (Y : ∀ i, Entry77Labels i → L)
    (q : U → MvPolynomial Entry77Vars L) (u : U)
    (poly : MvPolynomial Entry77Vars L) (k : Fin d → ℕ) (P : ℝ)
    (bound : let j := Finsupp.equivFunOnFinite.symm k
             ‖MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ)
                (entry77JetSeries σ v g₂ a) (rename entry77JetRename (q u))) -
              MvPowerSeries.coeff j (eval₂Hom (MvPowerSeries.C.comp φ)
                (entry77JetTargetSeries σ w g₂' a B) poly)‖ ≤ (2:ℝ)^(-40*P)) :
    ‖eval₂Hom σ (fun ij => B ij.1 ij.2)
        (entry77JetTargetPoly w g₂' a (MvPolynomial.map (algebraMap L F) poly) k) -
      σ (jetAtPoint (denom Entry77Labels) (fun i => frameManyW g₂ Y (a i)) q (point ok v) u k)‖ ≤
      (2:ℝ)^(-40*P) := by
  rw [norm_sub_rev,entry77JetPoint_actual σ v g₂ a h Y q u k,compat,
    ← entry77JetTarget_coeff σ w g₂' a B,eval₂Hom_map_hom]
  have he : (MvPowerSeries.C.comp σ : F →+* MvPowerSeries (Fin d) K).comp (algebraMap L F) =
      MvPowerSeries.C.comp φ := by rw [← compat]; rfl
  rw [he]
  exact bound
#print axioms entry77JetPair
end
end Q484.Katz
