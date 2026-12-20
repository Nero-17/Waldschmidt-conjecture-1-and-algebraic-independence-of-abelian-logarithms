import Q484.Katz.Entry77CenterModel
import Q484.Katz.Geometric

namespace Q484.Katz
open Filter Topology WeierstrassCurve
variable {L K : Type} [Field L] [NormedField K] [Algebra L K] [IsUltrametricDist K]

private theorem entry77_close {f : ℕ → K} {a : K} (h : Tendsto f atTop (𝓝 a)) :
    ∀ᶠ n in atTop, (‖a‖ ≤ 1 → ‖f n‖ ≤ 1) ∧ (‖a‖ = 1 → ‖f n‖ = 1) := by
  filter_upwards [h.eventually (Metric.ball_mem_nhds a zero_lt_one)] with n hn
  change dist (f n) a < 1 at hn
  rw [dist_eq_norm] at hn
  have upper (ha : ‖a‖ ≤ 1) : ‖f n‖ ≤ 1 := by
    simpa only [sub_add_cancel] using
      (IsUltrametricDist.norm_add_le_max (f n - a) a).trans (max_le hn.le ha)
  refine ⟨upper,fun ha => le_antisymm (upper ha.le) ?_⟩
  have b := IsUltrametricDist.norm_add_le_max (a - f n) (f n)
  rw [sub_add_cancel, ha, norm_sub_rev] at b
  exact (le_max_iff.mp b).resolve_left hn.not_ge

set_option maxHeartbeats 2200000 in
theorem entry77_potential_dense (dense : DenseRange (algebraMap L K))
    (good : ∀ (W : WeierstrassCurve L) [W.IsElliptic], ‖algebraMap L K W.j‖ ≤ 1 →
      potentialGood (W.map (algebraMap L K))) : entry77Potential L K := by
  classical
  intro W _ hj
  obtain ⟨v,h₁,h₂,h₃,h₄,h₆,hΔ⟩ := good W hj
  have approx (x : K) : ∃ a : ℕ → L, Tendsto (fun n => algebraMap L K (a n)) atTop (𝓝 x) := by
    obtain ⟨b,hb,lim⟩ := mem_closure_iff_seq_limit.mp (dense x)
    change ∀ n, ∃ y : L, algebraMap L K y = b n at hb
    choose a ha using hb
    exact ⟨a,by simpa only [ha] using lim⟩
  obtain ⟨u,hu⟩ := approx (v.u : K)
  obtain ⟨r,hr⟩ := approx v.r
  obtain ⟨s,hs⟩ := approx v.s
  obtain ⟨t,ht⟩ := approx v.t
  let U (n : ℕ) := if h : u n = 0 then (1 : Lˣ) else Units.mk0 (u n) h
  have hU : Tendsto (fun n => algebraMap L K (U n : L)) atTop (𝓝 (v.u : K)) := by
    apply hu.congr'
    filter_upwards [hu.eventually (eventually_ne_nhds v.u.ne_zero)] with n hn
    have nz : u n ≠ 0 := fun e => hn (by simp [Function.comp_apply,e])
    simp [U,nz]
  have hi := hU.inv₀ v.u.ne_zero
  let w (n : ℕ) : VariableChange L := ⟨U n,r n,s n,t n⟩
  let Y := W.map (algebraMap L K)
  let V (n : ℕ) := (w n).map (algebraMap L K) • Y

  have a₁ : Tendsto (fun n => (V n).a₁) atTop (𝓝 (v • Y).a₁) := by
    simp only [V,w,variableChange_def,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  have a₂ : Tendsto (fun n => (V n).a₂) atTop (𝓝 (v • Y).a₂) := by
    simp only [V,w,variableChange_def,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  have a₃ : Tendsto (fun n => (V n).a₃) atTop (𝓝 (v • Y).a₃) := by
    simp only [V,w,variableChange_def,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  have a₄ : Tendsto (fun n => (V n).a₄) atTop (𝓝 (v • Y).a₄) := by
    simp only [V,w,variableChange_def,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  have a₆ : Tendsto (fun n => (V n).a₆) atTop (𝓝 (v • Y).a₆) := by
    simp only [V,w,variableChange_def,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  have d : Tendsto (fun n => (V n).Δ) atTop (𝓝 (v • Y).Δ) := by
    simp only [V,w,variableChange_Δ,VariableChange.map,Units.val_inv_eq_inv_val,Units.coe_map,MonoidHom.coe_ofClass,map_inv₀]
    first | fun_prop | apply_rules [Filter.Tendsto.mul, Filter.Tendsto.add, Filter.Tendsto.sub, Filter.Tendsto.pow, tendsto_const_nhds, hi, hr, hs, ht]
  obtain ⟨n,b₁,b₂,b₃,b₄,b₆,bΔ⟩ := ((entry77_close a₁).and ((entry77_close a₂).and
    ((entry77_close a₃).and ((entry77_close a₄).and ((entry77_close a₆).and (entry77_close d)))))).exists
  refine ⟨w n,?_⟩
  rw [← map_variableChange]
  exact ⟨b₁.1 h₁,b₂.1 h₂,b₃.1 h₃,b₄.1 h₄,b₆.1 h₆,bΔ.2 hΔ⟩

#print axioms entry77_potential_dense
end Q484.Katz
