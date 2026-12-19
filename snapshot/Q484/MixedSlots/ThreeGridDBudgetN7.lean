import Q484.MixedSlots.ThreeGridCommonBallsN6
import Q484.MixedSlots.ThreeGridDDirectionNormN7
import Q484.MixedSlots.ThreeGridDDetN6
namespace Q484.Crystal.NeroFirstCopy
open Q484.ChartPhysical Q484.Tubes Q484.FourierCut Q484.Arch Q484.Scales Metric Filter
open scoped Matrix Classical PeriodPair
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true

theorem threeGridDBudgetN7 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {D : ℕ} (e : Coord I J ≃ Fin D) (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : IsUnit Ω₀.det) (pp : Label I J → PeriodPair) :
    let τ := 2 * Real.pi * Complex.I
    let tangent := receiveMatrix e τ (fun _ => τ • Ω₀⁻¹)
    let z := fun i => threeGridDReadN7 e τ tangent i 0
    let w := fun i => threeGridDReadN7 e τ tangent i 1
    let gen := threeGridManyVectorN6 pp z w
    (∀ i x a, ‖threeGridDReadN7 e τ tangent i a x‖ ≤ 2 * threeGridDMaxN7 Ω₀ * ‖x‖) ∧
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
  intro τ tangent z w gen
  have hd : 0 < D := lt_of_le_of_lt (Nat.zero_le _) (e (.inl ())).isLt
  have hτ : τ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have htan : tangent.det ≠ 0 := by
    apply receiveMatrix_det_ne_zero e τ _ hτ
    intro i
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (pow_ne_zero _ hτ) (inv_ne_zero hΩ.ne_zero)
  refine ⟨threeGridDDirectionNormN7 e τ Ω₀ hΩ htan, ?_⟩
  obtain ⟨b,hb⟩ : ∃ b, Ω₀ 0 b ≠ 0 := by
    by_contra! hn
    exact hΩ.ne_zero (by simp [Matrix.det_fin_two, hn])
  let v : Fin D → ℝ := fun j =>
    Sum.elim (fun _ => 0) (fun p => if p.2 = b then 1 else 0) (e.symm j)
  have hv (i : Label I J) : z i (complexify v) ≠ 0 := by
    have h := congrFun (threeGridDInverseReadN7 e τ (fun _ => Ω₀)
      (fun _ => hΩ) htan i (complexify v)) 0
    change z i (complexify v) = Ω₀.mulVec
      (fun a => complexify v (threeGridDSlotN7 e i a)) 0 at h
    rw [h]
    have hv' (a : Fin 2) : complexify v (threeGridDSlotN7 e i a) =
        if a = b then (1 : ℂ) else 0 := by
      change ((v (e (.inr (i,a)))) : ℂ) = _
      by_cases hab : a = b <;> simp [v, hab]
    simp only [Matrix.mulVec, dotProduct, hv', mul_ite, mul_one, mul_zero]
    simpa using hb
  obtain ⟨p,T,h,_,_,hs,hballs⟩ := threeGridCoverN6 pp z w
  obtain ⟨c,C,hc,hC,sites⟩ := threeGridSitesN6 hd z v hv h hs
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
#print axioms threeGridDBudgetN7
end Q484.Crystal.NeroFirstCopy
