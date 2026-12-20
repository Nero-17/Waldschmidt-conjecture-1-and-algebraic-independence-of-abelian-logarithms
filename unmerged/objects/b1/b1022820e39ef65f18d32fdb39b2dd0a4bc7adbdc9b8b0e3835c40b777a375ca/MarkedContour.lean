import Q484.HeightComplex.MarkedNegativeCoeff
namespace Q484.Height.FW
open Filter Topology
noncomputable section

def ContourLaw (P : Periods) (S : Finset ℂ) : Prop :=
  ∀ L r B, Hyp P S L r B →
    (∑ u ∈ S, negativeCoeff L r u 0) = 0 ∧
    ∀ z w, away P S (4*r) z → away P S (4*r) w →
      L z - L w = ∑ u ∈ S, (laurentCircle P L r u z - laurentCircle P L r u w)

def offMarks (P : Periods) (S : Finset ℂ) (x : ℂ) :=
  ∀ u ∈ S, ∀ k, x - u ≠ period P k

def offOrbit (P : Periods) (z x : ℂ) := ∀ k, z - x ≠ period P k

/-- An optional extra orbit of at most simple poles. The distinguished
point can be a mark only when the extra residue is zero. -/
def extraPole (P : Periods) (S : Finset ℂ) (r : ℝ) (F : ℂ → ℂ) (z c : ℂ) :=
  (away P S (4*r) z ∨ z ∈ S ∧ c = 0) ∧
  (∀ x, offMarks P S x → offOrbit P z x → AnalyticAt ℂ F x) ∧
  ∀ x, offMarks P S x → ∀ k, z - x = period P k →
    Tendsto (fun t => (t-x) * F t) (𝓝[≠] x) (𝓝 c)

/-- Residue theorem on a punctured complex torus applied to the periodic
difference F-G. The removed discs are integrated counterclockwise. -/
def TorusResidues (P : Periods) : Prop :=
  ∀ (S : Finset ℂ) (r : ℝ), 0 < r →
    (∀ u ∈ S, ∀ v ∈ S, ∀ k, u ≠ v ∨ k ≠ 0 → 2*r < ‖u - v - period P k‖) →
    ∀ (F G : ℂ → ℂ) (z w c d : ℂ),
      extraPole P S r F z c → extraPole P S r G w d →
      (∀ k x, offMarks P S x → offOrbit P z x → offOrbit P w x →
        F (x + period P k) - G (x + period P k) = F x - G x) →
      (∑ u ∈ S, ((2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral F u r -
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral G u r)) = d - c

structure ZetaPoles (P : Periods) : Prop where
  regular : ∀ x, (∀ k, x ≠ period P k) → AnalyticAt ℂ (zeta P) x
  quasi : ∀ k, ∃ c, ∀ x, (∀ j, x ≠ period P j) →
    zeta P (x - period P k) = zeta P x + c
  principal : ∀ k, Tendsto (fun t => (t - period P k) * zeta P t)
    (𝓝[≠] (period P k)) (𝓝 1)

variable {P : Periods} {S : Finset ℂ} {L : ℂ → ℂ} {r B : ℝ}

theorem kernelPole (H : ZetaPoles P) (h : Hyp P S L r B) (z : ℂ)
    (hz : away P S (4*r) z) :
    extraPole P S r (fun t => L t * zeta P (z-t)) z (-L z) := by
  refine ⟨.inl hz, fun x hx ho => (h.regular x hx).mul
    ((H.regular (z-x) ho).comp (analyticAt_const.sub analyticAt_id)), ?_⟩
  intro x hx k he
  have ht : Tendsto (fun t => z-t) (𝓝[≠] x) (𝓝[≠] (period P k)) := by
    rw [← he]
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.sub continuous_id).continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change z-t ≠ z-x
    exact fun e => ht (sub_right_injective e)
  have lim := Tendsto.mul ((h.regular x hx).continuousAt.continuousWithinAt
    (s := ({x} : Set ℂ)ᶜ)) ((H.principal k).comp ht)
  have eq : L z = L x := by
    rw [show z = x + period P k from by linear_combination he]
    exact h.periodic k x hx
  rw [eq]
  have neg := lim.neg
  rw [mul_one] at neg
  apply neg.congr'
  filter_upwards with t
  simp only [Function.comp_apply, ← he]
  ring

theorem contourLaw_of_residues (R : TorusResidues P) (H : ZetaPoles P) :
    ContourLaw P S := by
  intro L r B h
  have reg (F : ℂ → ℂ) (hf : ∀ x, offMarks P S x → AnalyticAt ℂ F x) :
      extraPole P S r F 0 0 := by
    refine ⟨.inr ⟨h.origin,rfl⟩,fun x hx _ => hf x hx,?_⟩
    intro x hx k he
    exact False.elim (hx 0 h.origin (-k) (by
      simp [period] at he ⊢
      linear_combination -he))
  constructor
  · have e := R S r h.small.1 h.disjoint L (fun _ => 0) 0 0 0 0
      (reg L h.regular) (reg _ (fun _ _ => analyticAt_const))
      (fun k x hx _ _ => by rw [h.periodic k x hx])
    have zero (u : ℂ) : circleIntegral (fun _ => (0 : ℂ)) u r = 0 := by
      simp [circleIntegral]
    simpa only [negativeCoeff,pow_zero,mul_one,zero,smul_zero,sub_zero] using e
  intro z w hz hw
  have e := R S r h.small.1 h.disjoint _ _ _ _ _ _
    (kernelPole H h z hz) (kernelPole H h w hw) (by
      intro k x hx ho hp
      obtain ⟨c,hc⟩ := H.quasi k
      rw [h.periodic k x hx, ← sub_sub z x, ← sub_sub w x, hc _ ho, hc _ hp]
      ring)
  rw [neg_sub_neg] at e
  exact e.symm
#print axioms contourLaw_of_residues
end
end Q484.Height.FW


