import Q484.TraceFull.AsymCharge
import Q484.TraceFull.AsymRound
import Q484.TraceFull.AsymATG

namespace Q484.SingleCrystal
open Q484.TraceFull Q484.Quant Q484.Scales Q484.Tensor Q484.Criterion
open Q484.MovingCompare Filter Real
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem stationBudget {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {α β C δ : ℝ} (ha : 0 < α) (hβ : 0 < β) (hc : 0 ≤ C) (hδ : β+C+3 < δ)
    (c : ℝ) (e E L w bound : ℕ) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let u := (U : ℝ)
      let R := smoothR (m i)
      let t := U^100
      let q := upperQ α (m i) (D i)
      let r : ℕ := 2^U
      let B := (2:ℝ)^((m i)^bound)
      let tol := (2:ℝ)^(-(u^350))
      let a₀ := (2:ℝ)^(-(u^390))
      let γ := (sqrt (1 + 4 * ((u^20)⁻¹)^2) - 1) / 2
      40 ≤ u ∧ (m i : ℝ)*(4*u^102) ≤ q ∧ 0 < 4*u^102 ∧
      0 ≤ tol ∧ tol < 1 ∧ (3/log 2)*tol + (4*u^102)⁻¹ < 1 ∧
      ((3/log 2)*tol + (4*u^102)⁻¹)*u^102 ≤ 1 ∧
      ∀ {I J T V ι : Type} [Fintype I] [Fintype J] [Fintype T] [Nonempty T]
        [Fintype ι] [DecidableEq ι] (places : Finset V) (N bits width f : ℕ) (H P diam : ℝ)
        (Z : EuclideanSpace ℂ ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width)))
        (err : V → (ι → Fin N) → ℝ),
        bits ≤ U → width ≤ 2^U → f ≤ m i ^ e → H ≤ (m i:ℝ)*R^c →
        (∀ a b, ‖Z (a,b)‖ ≤ 1) → 0 ≤ diam → diam ≤ 3 →
        Fintype.card I + Fintype.card J ≤ 2^(2*U^2) → Fintype.card T ≤ 2^(U^2) →
        (m i:ℝ) ≤ P → places.card ≤ m i^E → N ≤ m i^L → Fintype.card ι ≤ w →
        (∀ v ∈ places, ∀ j, err v j ≤ discTraceError P R β C δ) →
        let degree := 1 + t*(2+2*bits)
        let rows := sqrt (Fintype.card (StationStreams bits width t))
        let η := (2:ℝ)^(-(u^400))*‖Z‖
        let M₀ := 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^H
        let paths := (Fintype.card T : ℝ) * (Fintype.card (StationPath bits I (I ⊕ J)) : ℝ)^t
        let mass := paths * (2 * (2 * (r : ℝ) + 1))^degree
        let loss := rows * (2 * (paths * ((degree : ℝ) * (2 / (2 : ℝ)^r) * B^degree)))
        let b₀ := loss + rows * (2 * mass / (2 : ℝ)^(m i))
        m i ≤ r*degree ∧
        rows * (t * η * (1+η)^t) + f * (2:ℝ)^(-(q:ℤ)) * (rows * M₀^t) ≤ a₀ ∧
        a₀ + (∑ v ∈ places, ∑ j, err v j) + b₀ ≤ tol ∧
        diam * (log (Fintype.card (PairedIndex r degree T)) / log 2) ≤ u^4 ∧
        1 + diam * (log 3 / log 2) + u^4 < (t:ℝ) * γ / 2 := by
  filter_upwards [asymCharge h hk ha c e, asymRound h hk bound, eventuallyATG h hk ha,
    disc_error_sum h k E L w hβ hc hδ, moving_cost_profile h hk ha 0,
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 40)]
    with i charge roundBound atg sumBound cost hu
  intro U u R t q r B tol a₀ γ
  have hU : 40 ≤ U := hu
  have hu' : 40 ≤ u := by unfold u; exact_mod_cast hU
  have h1 : 1 ≤ u := by linarith
  refine ⟨hu',cost.hbig (m i) (by simp),cost.hA,by unfold tol; positivity,
    cost.htol,cost.hsmall,cost.hfinal _ le_rfl,?_⟩
  intro I J T V ι _ _ _ _ _ _ places N bits width f H P diam Z err hb hw hf hH hZ
    hd₀ hd hIJ hT hp hv hn hι he degree rows η M₀ paths mass loss b₀
  have hsq : U ≤ U^2 := Nat.le_self_pow (by decide) _
  have hdeg := asymRoundDegree (by omega : 8 ≤ U) (hb.trans hsq) (le_refl (U^100))
  have hsum : (∑ v ∈ places, ∑ j, err v j) ≤ a₀ :=
    (Finset.sum_le_sum (fun v hv' => Finset.sum_le_sum (fun j _ => he v hv' j))).trans
      (sumBound P hp ι V places N hv hn hι)
  obtain ⟨hprec,htail⟩ := roundBound (I := I) (J := J) (T := T)
    bits width t a₀ (hb.trans hsq) (hw.trans (Nat.pow_le_pow_right (by decide) hsq))
    le_rfl hIJ hT (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (neg_le_neg (pow_le_pow_right₀ h1 (by decide : 380 ≤ 390))))
  have ho := atg 0 1 r degree T 0 diam diam one_pos
    (by simp; linarith) le_rfl hdeg hT le_rfl (by positivity) hd₀ hd hd
  exact ⟨hprec,charge bits width f H Z hb hw hf hH hZ,
    (add_le_add (add_le_add (le_refl a₀) hsum) (le_refl b₀)).trans htail,ho.ho,ho.budget⟩

#print axioms stationBudget
end Q484.SingleCrystal
