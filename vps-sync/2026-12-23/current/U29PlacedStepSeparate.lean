import Q484.Unnumbered20.NormalWire
import Q484.Spectral.PlacedStep
import Q484.Spectral.PlacedPositive

namespace Q484.Unnumbered20
open Real Q484.Spectral Q484.Tensor
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem u29PlacedStepSeparate {S C H : Type} [Fintype S] [Fintype C] [Fintype H]
    (G : OrdinarySystem S) (p : Bool × Bool → S) (hp : Function.Surjective p)
    (z : S → ℝ × ℝ) (a U ℓ u c h : ℝ) {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f) (normal : ProbeNormal f.cost z G a)
    (hu : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hproj : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a)
    (horiz : cartesianLength (z (p (false,false))) (z (p (true,true))) = u)
    (incl : cartesianLength (z (p (false,true))) (z (p (true,false))) = ℓ)
    (left : cartesianLength (z (p (false,false))) (z (p (false,true))) ≤ (U^20)⁻¹)
    (right : cartesianLength (z (p (true,false))) (z (p (true,true))) ≤ (U^20)⁻¹)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    let main : FourTensor (correctionTarget C H) := fun x =>
      wireEnd (x (true,true)) (x (false,false)) *
        L (x (true,false)).1 (x (true,false)).2 (x (false,true))
    let corr : FourTensor (correctionTarget C H) := fun x =>
      (if (x (true,false)).1 then A else B)
        (x (true,true),(x (true,false)).2) (x (false,false),x (false,true))
    actualStep L A B = main + corr ∧
    G.placed p (correctionTarget C H) main ≤ exp ((u*c+ℓ*h)*log 2/a) ∧
    G.placed p (correctionTarget C H) corr ≤
      exp ((u*c+ℓ*h-350*ℓ*(log U/log 2))*log 2/a) ∧
    (corr = 0 → G.placed p (correctionTarget C H) corr = 0) := by
  intro main corr
  have hm : G.placed p (mainSource C H) mainWires ≤ exp ((u*c+ℓ*h)*log 2/a) := by
    refine mainWireCost (G.placed p (mainSource C H))
      (G.placed p (mainSource C Unit)) (G.placed p (mainSource Unit H))
      a u ℓ c h (placedMainProduct G p) ?_ ?_ (G.placedNonneg _ _ _)
    · rw [placedMainHorizontal, ← horiz]
      simpa only [mul_assoc, Bool.not_false, Bool.not_true] using
        (normal_wire_bound ord hf normal ha (fun b => p (b,b)) C _ le_rfl (c * log 2) hcard).2
    · rw [placedMainInclined, ← incl]
      simpa only [mul_assoc, Bool.not_false, Bool.not_true] using
        (normal_wire_bound ord hf normal ha (fun b => p (b,!b)) H _ le_rfl (h * log 2) haux).2
  have mainLe := (G.placedMono p (mainMaps C L) mainWires).trans hm
  rw [mainWire_restriction] at mainLe
  refine ⟨rfl,mainLe,?_,G.placedZero p (correctionTarget C H) corr⟩
  by_cases zero : corr = 0
  · rw [G.placedZero p (correctionTarget C H) corr zero]
    exact (exp_pos _).le
  obtain ⟨r,hr,M,eq⟩ := correctionWire_restriction A B
  have hw : G.placed p (correctionSource C (Fin r)) correctionWires ≤
      exp ((ℓ*(1+c+h-500*(log U/log 2))+2*(U^20)⁻¹*c)*log 2/a) := by
    refine correctionWireCost (fun n => G.placed p (correctionSource C (Fin n)))
      (G.placedMatrix (p (false,false)) (p (false,true)))
      (G.placedMatrix (p (true,false)) (p (true,true)))
      (fun _ => G.placedMatrix (p (false,true)) (p (true,false)))
      (fun _ => G.placedThree p) a U ℓ c h (A.rank + B.rank) hcard
      (edgeRank A B (by linarith only [hu]) hcard haux hA hB) ?_ ?_ ?_ r hr
    · exact fun d hD => normal_wire_bound ord hf normal ha
        (fun b : Bool => if b then p (false,true) else p (false,false)) C _ left d hD
    · exact fun d hD => normal_wire_bound ord hf normal ha
        (fun b : Bool => if b then p (true,true) else p (true,false)) C _ right d hD
    · intro n d hD
      apply normal_wire_bound ord hf normal ha
        (fun b : Bool => if b then p (true,false) else p (false,true)) (Fin n) _ incl.le d
      simpa only [Fintype.card_fin] using hD
  have corrLe := (G.placedMono p M correctionWires).trans hw
  rw [eq] at corrLe
  refine corrLe.trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (correctionSavingAtStations (by linarith only [hu]) hl hproj hd hc)
    (Real.log_nonneg (by norm_num))) ha.le

#print axioms u29PlacedStepSeparate
end Q484.Unnumbered20
