import Q484.QuantFull.LayerBudget
namespace Q484.QuantTheta
open Q484.MovingCompare Q484.Stopping
open scoped Classical
variable {κ : Type} {N : ℕ}
def commonSatisfies (θ : ℝ) {d k N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η : ℝ) (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) : Prop :=
  Q484.ThetaPlace.satisfies θ S D η W ∧ ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
    ∃ R : ℝ, (∀ i, ‖(v i).val‖ ≤ R) ∧ D ^ (η + (1+θ) * exponent d k * k * w) * R ^ w ≤
      ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)

theorem sideCommonBudget [Fintype κ] {d k w : ℕ} (e : (Fin k → Fin d) ≃ κ)
    (S : AddSubgroup (κ → ZMod N)) (W : Submodule ℚ (κ → ℚ))
    (hw : 0 < w) (v : Module.Basis (Fin w) ℤ (rationalLattice W))
    {θ D η b q y : ℝ} (hD : 1 ≤ D) (hb : ∀ i, ‖(v i).val‖ ≤ Real.exp b)
    (hq : η + (1+θ)*exponent d k*k*w ≤ q)
    (hcost : q*Real.log D + w*b ≤ y)
    (hi : Real.exp y ≤ ((S ⊔ (rationalLattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)) :
    commonSatisfies θ (S.map (permute e N).toAddMonoidHom) D η (pull e W) := by
  refine ⟨sideBudget e S W hw v hD hb hq hcost hi, w,hw,v.map (latticeEquiv e W),Real.exp b,?_,?_⟩
  · intro i
    apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro t
    exact (norm_le_pi_norm (v i).val (e t)).trans (hb i)
  rw [permutedIndex, ← Real.exp_nat_mul]
  refine le_trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD hq) le_rfl
    (by positivity) (Real.rpow_nonneg (zero_le_one.trans hD) _)) (le_trans ?_ hi)
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hD), ← Real.exp_add, mul_comm (Real.log D)]
  exact Real.exp_le_exp.mpr hcost

end Q484.QuantTheta
namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Q484.MovingCompare Q484.QuantTheta Filter
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 2400000 in
theorem QuantitativeInput.commonLayerBudgetsFixed (x : QuantitativeInput r u E z)
    (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40)) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∀ {β L : ℝ}, 0 < β → β < 1 → 0 < L →
    (∀ w : ℕ, w ≤ u-j → a*((1+x.θ)*(k:ℝ))*w < L) →
    Tendsto (fun n => (x.rowBits A 4 n j : ℝ) / Real.log (stageD β L (x.powerStage A n j)))
      atTop (nhds 0) →
    ∃ η : ℝ, 0 < η ∧
    ∀ᶠ n in atTop,
      let y := x.powerStage A n j
      let D := stageD β L y
      ∀ F : Set ((Fin k → Letter ι) → ℤ),
      (∀ f ∈ F, ∀ w, (f w).natAbs ≤ 2 ^ x.rowBits A 4 n j) →
      0 < Module.finrank ℤ (integralSolutions F) →
      Module.finrank ℂ (equationSpace ℂ F) ≤ u-j →
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let W := equationSpace ℚ F
        let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
        let idx := fun U => ((S ⊔ (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        (D^L ≤ idx W → commonSatisfies x.θ group (⌈D⌉₊:ℝ) η (pull e W)) ∧
        (V ≠ ⊥ → Real.exp ((Real.log 2/40)*y) ≤ idx V →
          commonSatisfies x.θ group (⌈D⌉₊:ℝ) η (pull e V)) := by
  intro k a β L hβ hβ' hL hgap hrow
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  have ha : 0 < a := by unfold a exponent; positivity
  let rate := (1+x.θ)*a*(k:ℝ)
  have ht := x.ht
  have hr₀ : 0 ≤ rate := by unfold rate; positivity
  have hmargin : rate*((u-j:ℕ):ℝ) < L := by
    have h := hgap (u-j) le_rfl
    unfold rate k
    convert h using 1
    ring
  let η := (L-rate*((u-j:ℕ):ℝ))/2
  have hη : 0 < η := half_pos (sub_pos.mpr hmargin)
  let q := η + rate*((u-j:ℕ):ℝ)
  have hq : 0 ≤ q := by unfold q; positivity
  have hqL : q < L := by unfold q η; linarith only [hmargin]
  refine ⟨η,hη,?_⟩
  have lim := x.layer_side_limit hr u x.sectionCost x.sectionCost hA hsize hq hqL hq hβ hβ' j hj hrow
  have top := (stageD_top hβ hL).comp (x.powerStage_tendsto (zero_lt_one.trans_le hA) hj)
  filter_upwards [lim,top.eventually (eventually_ge_atTop 1)] with n hlim hD
  intro y D F hF hpos hrank N S W V idx group
  change 1 ≤ D at hD
  have hceil : 1 ≤ (⌈D⌉₊:ℝ) := hD.trans (Nat.le_ceil _)
  have hW : Module.finrank ℚ W ≤ u-j := (equation_rank_transfer F).symm.le.trans hrank
  have width {U : Submodule ℚ ((Fin k → Letter ι) → ℚ)} (hU : U ≤ W)
      {w : ℕ} (v : Module.Basis (Fin w) ℤ (rationalLattice U)) :
      w ≤ u ∧ η + (1+x.θ)*a*k*w ≤ q := by
    have hw := (rationalRank (rationalLattice U) U (fun _ h => h)).trans
      ((Submodule.finrank_mono hU).trans hW)
    rw [Module.finrank_eq_card_basis v,Fintype.card_fin] at hw
    exact ⟨hw.trans (Nat.sub_le _ _),add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hr₀)⟩
  have hc := x.sectionCost_pos
  constructor
  · intro hi
    obtain ⟨w,hw,v,hv⟩ := x.first_side (x.rowBits A 4 n j) F hF hpos
    obtain ⟨hwu,hq'⟩ := width (U := W) le_rfl v
    refine sideCommonBudget e S W hw v hceil hv hq' ?_ (y := L * Real.log D) ?_
    · rw [← mul_assoc]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwu) hc.le) (by positivity))).trans hlim.1
    · rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hD)]
      exact hi
  · intro hV hi
    obtain ⟨w,hw,v,hv⟩ := x.section_side n (x.rowBits A 4 n j) F hF hV
    obtain ⟨hwu,hq'⟩ := width (U := V) inf_le_left v
    have hlog := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (coeffHeight_min (x.f n)))
    refine sideCommonBudget e S V hw v hceil hv hq' ?_ hi
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwu) (by positivity))).trans hlim.2

set_option maxHeartbeats 2400000 in
theorem QuantitativeInput.commonLayerBudgets (x : QuantitativeInput r u E z)
    (hr : 0 < r) {d : ℕ} (hd : 0 < d)
    (e : (Fin (Fintype.card ι * r) → Fin d) ≃ (Fin (Fintype.card ι * r) → Letter ι))
    {A : ℝ} (hA : 1 ≤ A) (hsize : 4*(u:ℝ) ≤ A*(Real.log 2/40)) (j : ℕ) (hj : j < u) :
    let k := Fintype.card ι * r
    let a := exponent d k
    ∃ β L η : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < a ∧ 0 < η ∧
    ∀ᶠ n in atTop,
      let y := x.powerStage A n j
      let D := stageD β L y
      ∀ F : Set ((Fin k → Letter ι) → ℤ),
      (∀ f ∈ F, ∀ w, (f w).natAbs ≤ 2 ^ x.rowBits A 4 n j) →
      0 < Module.finrank ℤ (integralSolutions F) →
      Module.finrank ℂ (equationSpace ℂ F) ≤ u-j →
      ∀ {N : ℕ} (S : AddSubgroup ((Fin k → Letter ι) → ZMod N)),
        let W := equationSpace ℚ F
        let V := W ⊓ LinearMap.ker (integralForm ℚ (x.c n))
        let idx := fun U => ((S ⊔ (rationalLattice U).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
        let group := S.map (permute e N).toAddMonoidHom
        (D^L ≤ idx W → commonSatisfies x.θ group (⌈D⌉₊:ℝ) η (pull e W)) ∧
        (V ≠ ⊥ → Real.exp ((Real.log 2/40)*y) ≤ idx V →
          commonSatisfies x.θ group (⌈D⌉₊:ℝ) η (pull e V)) := by
  intro k a
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hr
  have ha : 0 < a := by unfold a exponent; positivity
  obtain ⟨β,L,hβ,hβ',hL,hLβ,hgap,_,hrow,_⟩ := x.layer_parameters hr ha hA j hj
  obtain ⟨η,hη,h⟩ := x.commonLayerBudgetsFixed hr hd e hA hsize j hj hβ hβ' hL hgap hrow
  exact ⟨β,L,η,hβ,hβ',hL,hLβ,hη,h⟩

#print axioms QuantitativeInput.commonLayerBudgetsFixed
#print axioms QuantitativeInput.commonLayerBudgets
end Q484.Quant



