import Q484.HeightFull.MarkedOrbitLocalInverseSlope
import Q484.HeightFull.RankAnalyticLift
import Q484.Height.BernardiProjectiveGlobal

namespace Q484.Height
open Filter Topology
local instance u13StrictPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private theorem u13_ratio_strict {K : Type*} [NormedField K] (q t b : K)
    (ht : t ≠ 0) (hb : ‖b - 1‖ < 1 / 4) (hq : ‖q / (t / b) - 1‖ < 1 / 4) :
    ‖q - t‖ < ‖t‖ := by
  have hl : 1 / 2 < ‖b‖ := by
    have h := norm_sub_norm_le (1 : K) b
    rw [norm_one, norm_sub_rev] at h
    linarith
  have bn : b ≠ 0 := norm_pos_iff.mp (by linarith)
  have h : ‖q / (t / b) - b‖ < ‖b‖ := by
    apply lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ 1 _)
    rw [norm_sub_rev (1 : K) b]
    linarith
  have e : q - t = (q / (t / b) - b) * t / b := by
    field_simp
    <;> ring
  rw [e, norm_div, norm_mul, div_lt_iff₀ (norm_pos_iff.mpr bn), mul_comm ‖t‖]
  exact mul_lt_mul_of_pos_right h (norm_pos_iff.mpr ht)

open Q484.Signed
theorem u13_actual_log_strict (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (_hW : W.Δ ≠ 0)
    {P : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) P) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      ∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        let t := -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
        let q := bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
        t ≠ 0 ∧ ‖q - t‖ < ‖t‖ := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  obtain ⟨ny,hr,hs⟩ := bernardi_actual_origin W p.val
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)
  have pole := bernardi_pole_projective p.val _ (W.map (Int.castRingHom ℚ))
    bernardiX bernardiY _ _ hr hs ny
    (Eventually.of_forall fun A ha => by
      obtain ⟨h,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
        Function.injective_id A ha
      exact h.1)
    (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
  let L := comap (bernardiActualPoint W p.val) (𝓝 0)
  let b := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    1 + ((W.a₁ : ℚ_[p.val]) * ((bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])) +
      (W.a₃ : ℚ_[p.val]) * (bernardiY A : ℚ_[p.val])⁻¹) / 2
  have c (a : ℚ_[p.val]) : Tendsto (fun _ => a) L (𝓝 a) := tendsto_const_nhds
  have tb : Tendsto b L (𝓝 1) := by
    simpa [b] using (c 1).add ((((c W.a₁).mul hr).add ((c W.a₃).mul hs)).div (c 2) (by norm_num))
  have tu := bernardi_projective_t_tendsto W p.val hr hs
  have rad : (0 : ℝ) < 1 / 4 := by norm_num
  have eb := tb.eventually (Metric.ball_mem_nhds _ rad)
  have eq := tu.eventually (eventually_nhdsWithin_iff.mp
    ((Q484.HeightFull.markedOrbitLocalInverseSlope W p.val d).eventually
      (Metric.ball_mem_nhds _ rad)))
  have common := ny.and (pole.and (eb.and eq))
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp common
  obtain ⟨U,hUV,hopen,hzero⟩ := mem_nhds_iff.mp hV
  refine ⟨U,hopen,hzero,?_⟩
  intro A ha hA
  obtain ⟨yn,v,hb,hq⟩ := @hsub A (show bernardiActualPoint W p.val A ∈ V from hUV hA)
  have hv := v ha
  have nx : bernardiX A ≠ 0 := by
    intro h
    simp [h] at hv
  have ht : -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val]) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast nx)) (by exact_mod_cast yn ha)
  change b A ∈ Metric.ball 1 (1 / 4) at hb
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have bn : b A ≠ 0 := by
    intro he
    rw [he] at hb
    norm_num at hb
  refine ⟨ht, u13_ratio_strict _ _ (b A) ht hb ?_⟩
  unfold bernardiActualLog
  rw [(bernardiActualXY_map W p.val A).1, (bernardiActualXY_map W p.val A).2, neg_div]
  apply (show ∀ z : ℚ_[p.val], z ∈ Metric.ball 1 (1 / 4) → ‖z - 1‖ < 1 / 4 from
    fun z hz => by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  refine hq ?_
  change bernardiProjectiveT W p.val (bernardiX A) (bernardiY A) ≠ 0
  rw [neg_div] at ht
  exact div_ne_zero ht bn

#print axioms u13_actual_log_strict
end Q484.Height
