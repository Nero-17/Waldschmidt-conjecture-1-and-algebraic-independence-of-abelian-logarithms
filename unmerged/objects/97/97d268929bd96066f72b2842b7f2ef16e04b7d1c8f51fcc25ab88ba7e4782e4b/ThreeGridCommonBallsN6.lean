import Q484.MixedSlots.ThreeGridCoverN6
import Q484.MixedSlots.ThreeGridRealN6
import Q484.MixedSlots.ThreeGridSitesN6
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal Q484.Tubes Q484.FourierCut
open Q484.Arch Q484.Scales Metric Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem threeGridCommonBallsN6 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {D : ℕ} {ι : Type} [Fintype ι] {E : ι → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (slot : ι → Fin 2 ↪ Fin D)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (hd : 0 < D) :
    let pp := fun i => threeShiftPair (E := fun _ => E i) (fun _ => d i) (fun _ => hi i) 0
    let gen := threeGridManyVectorN6 pp (threeGridManyZN6 d e slot) (threeGridManyWN6 d e slot hi)
    ∃ (p : ℕ) (c C : ℝ), 0 < c ∧ 0 ≤ C ∧
      ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ {u : ℝ}, 0 ≤ u →
      ∀ᶠ n in atTop, let x := smoothR (m n)
      let η := (x ^ u)⁻¹
      ∀ (N W : ℕ), 0 < N → 1 ≤ (W : ℝ) → C ≤ W →
        8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ (B R : ℕ) (δ : ℝ), 0 < δ → (δ + 3 * η) * N ≤ B → B * W ^ 40 ≤ N →
      (2 * D + p) * R ^ 40 ≤ W ^ 40 →
      ∃ (bad : Finset (Fin D → Fin N)) (S : Set (Fin D → ℝ)),
        bad.card * R ^ 40 ≤ Fintype.card (Fin D → Fin N) ∧
        (∀ a ∉ bad, 3 * η ≤ Metric.infDist (gridPoint a) Sᶜ) ∧
        (∀ y ∈ S, ∀ i, δ ≤ y i ∧ y i ≤ 1 - δ) ∧
        generatorBalls gen S η (x ^ (u+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  intro pp gen
  obtain ⟨v,hv⟩ := threeGridRealN6 d e slot hi
  obtain ⟨p,T,h,_,_,hs,hballs⟩ := threeGridCoverN6 pp (threeGridManyZN6 d e slot) (threeGridManyWN6 d e slot hi)
  obtain ⟨c,C,hc,hC,sites⟩ := threeGridSitesN6 hd (threeGridManyZN6 d e slot) v hv h hs
  refine ⟨p,c,C,hc,hC,?_⟩
  intro m deg scale u hu
  filter_upwards [hballs scale hu] with n hb
  intro x η N W hn hw hcw he hm B R δ hδ hwidth hB hscale
  rw [← Fintype.card_fin p] at hscale
  obtain ⟨bad,S,hcard,hdist,hedge,hlow⟩ := sites N W η hn hw hcw he hm B R δ hδ hwidth hB hscale
  refine ⟨bad,S,hcard,hdist,hedge,?_⟩
  intro a ha
  apply hb δ hδ a
  have hne : (siteDomain δ (localPole T h η))ᶜ.Nonempty := by
    refine ⟨0,fun h0 => hδ.not_ge (h0.1 ⟨0,hd⟩).1⟩
  apply ha.trans_le
  apply (le_infDist hne).mpr
  intro y hy
  apply infDist_le_dist_of_mem
  intro hmem
  exact hy ⟨hedge y hmem,fun i hp => (hlow y hmem i).not_gt hp.2⟩
#print axioms threeGridCommonBallsN6
end Q484.ChartPhysical
