import Q484.HeightFull.ChosenTowerCoordRigid
import Q484.HeightFull.ChosenTowerCoordSlope
import Q484.HeightFull.RankStopTowerWindow
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.Signed.Direct Q484.Scales
open Q484.TraceNext Q484.MovingCompare Q484.CompareFull.Split Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
theorem chosenTowerJet {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (ha : 0 < α₁) (hα : α₁ ≤ exponent d k)
    (b : ℕ) (hb : k+59 ≤ b) :
    ∀ᶠ i in atTop, (jetOrder (seq i):ℝ) ≤ precision α₁ (seq i) (deg i)*(smoothR (seq i))^(b+14) := by
  filter_upwards [psiRankStopMassWindow scale ha hα b 0 hb] with i hw
  obtain ⟨hr,_,hp,_,_,_,_,_,_,_,_,_,_,hd⟩ := hw
  have h1 : 1 ≤ smoothR (seq i) := le_trans (by norm_num : (1:ℝ) ≤ 2) hr
  exact (hd 0 le_rfl _ (paper_jet_orders _ k h1).2).1.trans
    (mul_le_mul hp (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      ((Nat.cast_nonneg _).trans hp))

theorem chosenTowerCoordBounds {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
    (input : ∀ σ : K →+* ℂ, ∃ L, SignedPointPeriod (W.map σ) L)
    (h1 : IsIntegral ℤ W.a₁) (h2 : IsIntegral ℤ W.a₂)
    (h3 : IsIntegral ℤ W.a₃) (h4 : IsIntegral ℤ W.a₄)
    (h6 : IsIntegral ℤ W.a₆) (r s : ℕ) :
    ∀ᶠ m : ℕ in atTop, let N := m^(2*r)
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
      {G : Type} [AddCommGroup G] (D : WeierstrassCurve F)
      (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2),
      let E := W.baseChange F
      ∀ (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
        (π : G ≃+ killedBy N D.toAffine.Point)
        (coord : G → Fin 3 → F)
        (root : ZMod N ≃+ killedBy N (Additive Fˣ))
        (hz : coord 0 = 0)
        (hxy : ∀ P, P ≠ 0 →
          let T := (π P).val
          let x := affineCoords E.toAffine (jetLabelPoint e T) false
          let y := affineCoords E.toAffine (jetLabelPoint e T) true
          coord P 1 = x + E.b₂/12 ∧ coord P 2 = 2*y+E.a₁*x+E.a₃)
        (hs : ∀ P Q, P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 → coord P 1 ≠ coord Q 1 →
          coord P 0 + coord Q 0 - coord (P+Q) 0 =
            (coord P 2 - coord Q 2) / (2 * (coord P 1 - coord Q 1))),
        (∀ t, ((root t).val.toMul : F) ^ N = 1) ∧
        (∀ P, N • P = 0 → ∀ j, IsIntegral ℤ (((12*N^4:ℕ):F)*coord P j)) ∧
        (∀ (σ : F →+* ℂ) P, N • P = 0 → ∀ j, ‖σ (coord P j)‖ ≤ Real.exp ((smoothR m)^2)) ∧
        0 ≤ (smoothR m)^2 ∧ (smoothR m)^2 ≤ (smoothR m)^(s+2) := by
  filter_upwards [psiManyCoord_long_bounds (fun _ : Unit => W) (fun _ => input)
    (fun _ => h1) (fun _ => h2) (fun _ => h3) (fun _ => h4) (fun _ => h6) r s] with m hm
  intro N nz F _ _ _ _ G _ D card E e π coord root hz hxy hs
  obtain ⟨b,law,hi,ha,h0,hmax⟩ := hm F F (fun _ => D) (fun _ => card) (fun _ => e)
  have he := chosenTowerCoordRigid D E e π coord card (b ()) (law ()) hz hxy hs
  refine ⟨fun t => ?_,fun P _ j => ?_,fun σ P _ j => ?_,h0,hmax⟩
  · exact congrArg (fun x : Additive Fˣ => (x.toMul : F))
      (show N • (root t).val = 0 from (root t).property)
  · rw [he P]
    exact hi () _ (π P).property j
  · rw [he P]
    exact ha σ () _ (π P).property j
#print axioms chosenTowerJet
#print axioms chosenTowerCoordBounds
end Q484.HeightFull
