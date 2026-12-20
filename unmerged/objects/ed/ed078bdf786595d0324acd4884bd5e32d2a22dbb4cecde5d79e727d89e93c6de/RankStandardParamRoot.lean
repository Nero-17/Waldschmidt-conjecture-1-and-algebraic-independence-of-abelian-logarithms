import Q484.Geometry.InverseCoordinates

namespace Q484.Height
open Filter Topology

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K]

def rankParamCubic (E : WeierstrassCurve K) (t w : K) :=
  t^3 + (E.a₁*t + E.a₂*t^2 + E.a₃*w + E.a₄*t*w + E.a₆*w^2)*w

theorem rankParamRoot (E : WeierstrassCurve K) :
    ∃ w : K → K, AnalyticAt K w 0 ∧ w 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, w t = rankParamCubic E t (w t)) ∧
      ∀ᶠ z : K × K in 𝓝 0, z.2 = rankParamCubic E z.1 z.2 → w z.1 = z.2 := by
  have ax : AnalyticAt K (fun z : K × K => z.1) 0 := (ContinuousLinearMap.fst K K K).analyticAt _
  have ay : AnalyticAt K (fun z : K × K => z.2) 0 := (ContinuousLinearMap.snd K K K).analyticAt _
  let B := fun z : K × K => E.a₁*z.1 + E.a₂*z.1^2 + E.a₃*z.2 + E.a₄*z.1*z.2 + E.a₆*z.2^2
  have ab : AnalyticAt K B 0 := by unfold B; fun_prop
  have hb : B 0 = 0 := by simp [B]
  let g := fun z : K × K => (z.1, z.2 - rankParamCubic E z.1 z.2)
  have ag : AnalyticAt K g 0 := by apply AnalyticAt.prod; exact ax; unfold rankParamCubic; fun_prop
  have g0 : g 0 = 0 := by simp [g,rankParamCubic]
  have dt := (hasFDerivAt_id (𝕜 := K) (0 : K × K)).fst
  have dw := (hasFDerivAt_id (𝕜 := K) (0 : K × K)).snd
  have dg : HasFDerivAt g (ContinuousLinearMap.id K (K × K)) 0 := by
    have h := dt.prodMk (dw.sub (((dt.mul dt).mul dt).add (ab.differentiableAt.hasFDerivAt.mul dw)))
    simp only [hb,id_eq,Prod.fst_zero,Prod.snd_zero,zero_mul,zero_smul,add_zero,sub_zero] at h
    convert h using 1
    · ext z <;> simp [g,rankParamCubic,B,pow_succ]
    · ext z <;> simp
  have sg : HasStrictFDerivAt g (ContinuousLinearMap.id K (K × K)) 0 :=
    dg.fderiv ▸ ag.hasStrictFDerivAt
  obtain ⟨s,_,s0,hr,hl,sa⟩ := Q484.Geometry.inverse_coordinates g0 sg
  let j := fun t : K => (t,(0:K))
  have aj : AnalyticAt K j 0 := by apply AnalyticAt.prod; exact analyticAt_id; exact analyticAt_const
  have tj : Tendsto j (𝓝 0) (𝓝 0) := aj.continuousAt.tendsto
  have cj : AnalyticAt K s (j 0) := sa ag
  have sj : AnalyticAt K (s ∘ j) 0 := cj.comp aj
  have asj := ((ContinuousLinearMap.snd K K K).analyticAt ((s ∘ j) 0)).comp sj
  refine ⟨fun t => (s (j t)).2, asj, ?_, ?_, ?_⟩
  · change (s 0).2 = 0
    rw [s0]; rfl
  · filter_upwards [tj.eventually hr] with t ht
    have a : (s (j t)).1 = t := congrArg Prod.fst ht
    have b : (s (j t)).2 - rankParamCubic E (s (j t)).1 (s (j t)).2 = 0 := congrArg Prod.snd ht
    rwa [a, sub_eq_zero] at b
  · filter_upwards [hl] with z hz he
    have eq : g z = j z.1 := by simp [g,j,he.symm]
    rw [← eq, hz]

end Q484.Height
#print axioms Q484.Height.rankParamRoot
