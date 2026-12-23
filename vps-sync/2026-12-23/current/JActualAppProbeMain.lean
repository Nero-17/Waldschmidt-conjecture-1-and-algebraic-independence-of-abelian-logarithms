import JActualAppProbeNodeWire
import Q484.Spectral.PlacedInstance
import Q484.Spectral.EdgeStep
import Q484.Spectral.PlacedOrdinary
import Q484.Spectral.PlacedMain
import Q484.Spectral.PlacedMainWire
import Q484.Spectral.PlacedThree
import Q484.Spectral.WireLaw

namespace Q484.Spectral
open Real
open scoped Classical

open Q484.Tensor Q484.Unnumbered20
theorem probeWireLength29 {S : Type} [Fintype S] {G : OrdinarySystem S}
    {z : S → ℝ × ℝ} {a : ℝ} {f : ProbeImage} (hf : targetImages completeOrdinaryTargetsN6 f)
    (hn : ProbeNormal f.cost z G a) (ha : 0 < a) (q : Bool → S) (D : Type) [Fintype D]
    (L : ℝ) (hl : cartesianLength (z (q false)) (z (q true)) ≤ L)
    (c : ℝ) (hc : (Fintype.card D : ℝ) ≤ exp c) :
    G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) ∈ Set.Icc 0
      (exp (L * c / a)) := by
  refine ⟨G.placedNonneg _ _ _, ?_⟩
  by_cases hd : 0 < Fintype.card D
  · have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    have hlog := log_le_log (by exact_mod_cast hd : (0:ℝ) < Fintype.card D) hc
    rw [log_exp] at hlog
    have hnn : 0 ≤ log (Fintype.card D) :=
      log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card D from hd))
    have hL : 0 ≤ L := (Real.sqrt_nonneg _).trans hl
    have hu := mul_le_mul ((f.short _ _).trans hl) hlog hnn hL
    have bound := div_le_div_of_nonneg_right hu h2.le
    rw [mul_div_assoc] at bound
    have hx := probePlacedTransport29 (f := f) hn ha q (fun _ => D)
      (fun y => wireEnd (y false) (y true)) (L*c/log 2)
      ((actualProbeNodeWire29 f hf (fun i => z (q i)) D).le.trans bound)
    rwa [div_mul_cancel₀ _ h2.ne'] at hx
  · haveI : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    have hz : incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true)) = 0 := by
      funext x
      exact isEmptyElim (((incidenceEquiv q (fun _ => D)).symm x) false)
    unfold OrdinarySystem.placed
    rw [hz, G.zero]
    exact (exp_pos _).le

set_option maxHeartbeats 2600000 in
theorem actualProbeMain29 {S C H : Type} [Fintype S] [Fintype C] [Fintype H]
    (G : OrdinarySystem S) (p : Bool × Bool → S) (hp : Function.Surjective p)
    (z : S → ℝ × ℝ) (a U ℓ u c h : ℝ) (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f) (hn : ProbeNormal f.cost z G a)
    (hu : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hproj : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hscale : a ≤ 2 * ℓ)
    (horiz : cartesianLength (z (p (false,false))) (z (p (true,true))) = u)
    (incl : cartesianLength (z (p (false,true))) (z (p (true,false))) = ℓ)
    (left : cartesianLength (z (p (false,false))) (z (p (false,true))) ≤ (U^20)⁻¹)
    (right : cartesianLength (z (p (true,false))) (z (p (true,true))) ≤ (U^20)⁻¹)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    G.placed p (correctionTarget C H) (actualStep L A B) ≤
      exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) := by
  refine stepCostOfEdges L A B (G.placed p (correctionTarget C H))
    (G.placed p (fun i => Bool × correctionTarget C H i))
    (G.placed p (mainSource C H)) (fun r => G.placed p (correctionSource C (Fin r)))
    (G.placedMono p) (G.placedBlock p hp _ Bool) (G.placedMono p) (fun _ => G.placedMono p)
    a U ℓ u c h hu hl hproj hd hc ha hscale
    (G.placed p (mainSource C Unit)) (G.placed p (mainSource Unit H))
    (placedMainProduct G p) ?_ ?_ (G.placedNonneg _ _ _)
    (G.placedMatrix (p (false,false)) (p (false,true)))
    (G.placedMatrix (p (true,false)) (p (true,true)))
    (fun _ => G.placedMatrix (p (false,true)) (p (true,false)))
    (fun _ => G.placedThree p) hcard haux hA hB ?_ ?_ ?_
  · rw [placedMainHorizontal, ← horiz]
    rw [mul_assoc (cartesianLength _ _) c]; exact (probeWireLength29 hf hn ha (fun b => p (b,b)) C _ le_rfl _ hcard).2
  · rw [placedMainInclined, ← incl]
    rw [mul_assoc (cartesianLength _ _) h]; exact (probeWireLength29 hf hn ha (fun b => p (b,!b)) H _ le_rfl _ haux).2
  · exact fun d hD => probeWireLength29 hf hn ha
      (fun b : Bool => if b then p (false,true) else p (false,false)) C _ left d hD
  · exact fun d hD => probeWireLength29 hf hn ha
      (fun b : Bool => if b then p (true,true) else p (true,false)) C _ right d hD
  · intro r d hD
    apply probeWireLength29 hf hn ha
      (fun b : Bool => if b then p (true,false) else p (false,true)) (Fin r) _ incl.le d
    simpa only [Fintype.card_fin] using hD

#print axioms actualProbeMain29
end Q484.Spectral


