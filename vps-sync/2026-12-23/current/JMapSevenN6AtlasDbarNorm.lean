import JMapSevenN6DbarOverlap
import JMapSevenN6DbarClosed

namespace Q484.Projection
open MeasureTheory
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X I : Type} [MeasurableSpace X] [Fintype I]

private theorem n6GlueNorm (μ : Measure X) [IsFiniteMeasure μ]
    (S : I → Set X) (hs : ∀ i, MeasurableSet (S i)) (cover : ∀ x, ∃ i, x ∈ S i)
    (F : I → X → ℝ) (hm : ∀ i, Measurable (F i))
    (agree : ∀ i j x, x ∈ S i → x ∈ S j → F j x = F i x)
    (B : ℝ) (hb : ∀ i x, 0 ≤ F i x ∧ F i x ≤ B) :
    ∃ g : X → ℝ, Measurable g ∧ (∀ i x, x ∈ S i → g x = F i x) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      eLpNorm g 2 μ ≤ μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal B := by
  classical
  choose k hk using cover
  let g := fun x => F (k x) x
  have eq (i x) (hx : x ∈ S i) : g x = F i x := agree i (k x) x hx (hk x)
  have mg : Measurable g := by
    intro T hT
    have pre : g ⁻¹' T = ⋃ i, S i ∩ F i ⁻¹' T := by
      ext x
      simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff]
      constructor
      · exact fun hx => ⟨k x,hk x,hx⟩
      · rintro ⟨i,hi,h⟩
        rwa [eq i x hi]
    rw [pre]
    exact MeasurableSet.iUnion fun i => (hs i).inter (hm i hT)
  have bd (x) : 0 ≤ g x ∧ g x ≤ B := hb (k x) x
  refine ⟨g,mg,eq,bd,?_⟩
  have hn (x) : ‖g x‖ ≤ B := by
    rw [Real.norm_of_nonneg (bd x).1]
    exact (bd x).2
  simpa only [ENNReal.toReal_ofNat] using
    (eLpNorm_le_of_ae_bound (p := 2) (μ := μ) mg.aestronglyMeasurable
      (Filter.Eventually.of_forall hn))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

theorem n6AtlasDbarNorm (μ : Measure X) [IsFiniteMeasure μ]
    (S : I → Set X) (hs : ∀ i, MeasurableSet (S i)) (cover : ∀ x, ∃ i, x ∈ S i)
    (z : I → X → V) (hz : ∀ i, Measurable (z i))
    (h f : I → V → ℂ) (a : I → V → ℝ) (ha : ∀ i, Continuous (a i))
    (ha0 : ∀ i y, 0 < a i y)
    (eta : ℝ) (he : 0 < eta) (M : ℕ) (B : ℝ)
    (est : ∀ i, N6CutoffEstimate (fun y => ‖h i y‖ * a i y) (a i) (f i) (h i) eta M B)
    (U : I → I → X → Set V) (b : I → I → X → V) (t : I → I → X → V → ℂ)
    (compat : ∀ i j x, x ∈ S i → x ∈ S j →
      let W := U i j x
      let c := b i j x
      let T := t i j x
      IsOpen W ∧ z i x ∈ W ∧
      (∀ w, w ∈ S i → w ∈ S j → z i w ∈ W → z j w = z i w + c) ∧
      (∀ y ∈ W, DifferentiableAt ℂ T y) ∧
      (∀ y ∈ W, h j (y+c) = T y * h i y) ∧
      (∀ y ∈ W, a i y = ‖T y‖ * a j (y+c)) ∧
      (∀ y ∈ W, 0 < ‖h i y‖ * a i y → f j (y+c) = f i y)) :
    let p := fun i y => n6Cut eta (fun v => ‖h i v‖ * a i v) y • (f i y * h i y ^ M)
    let d := fun i => n6Dbar (p i)
    let F := fun i y => ‖a i y ^ M • d i y‖
    (∀ i y u v, n6Dbar (fun w => d i w u) y v = n6Dbar (fun w => d i w v) y u) ∧
    (∀ i j x, x ∈ S i → x ∈ S j → ∀ y ∈ U i j x,
      p j (y + b i j x) = t i j x y ^ M * p i y ∧
      d j (y + b i j x) = t i j x y ^ M • d i y ∧
      F j (y + b i j x) = F i y) ∧
    ∃ g : X → ℝ, Measurable g ∧ (∀ i x, x ∈ S i → g x = F i (z i x)) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ B) ∧
      eLpNorm g 2 μ ≤ μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal B := by
  intro p d F
  have glue (i j x) (hi : x ∈ S i) (hj : x ∈ S j) (y) (hy : y ∈ U i j x) :
      p j (y + b i j x) = t i j x y ^ M * p i y ∧
      d j (y + b i j x) = t i j x y ^ M • d i y ∧
      F j (y + b i j x) = F i y := by
    obtain ⟨ho,_,_,ht,hh,hw,hf⟩ := compat i j x hi hj
    obtain ⟨_,_,hp,hd,_,hn,_⟩ := n6DbarOverlap (U i j x) ho (b i j x) (t i j x)
      (h i) (h j) (f i) (f j) (a i) (a j) eta he M B B ht hh hw hf (est i) (est j) y hy
    exact ⟨hp,hd,hn⟩
  refine ⟨fun i => n6DbarClosed (est i),glue,?_⟩
  refine n6GlueNorm μ S hs cover (fun i x => F i (z i x)) ?_ ?_ B ?_
  · intro i
    have smooth : ContDiff ℝ ∞ (p i) := (est i).2.2.2.2.1
    have hf' := smooth.continuous_fderiv (by simp)
    have cont : Continuous (fun y => a i y ^ M • d i y) := by
      unfold d n6Dbar n6Anti
      have ci : Continuous (fun _ : V => Complex.I) := continuous_const
      have c2 : Continuous (fun _ : V => (2 : ℝ)⁻¹) := continuous_const
      exact ((ha i).pow M).smul (c2.smul (hf'.add
        (ci.smul (hf'.clm_comp_const (Complex.I • ContinuousLinearMap.id ℝ V)))))
    exact cont.norm.measurable.comp (hz i)
  · intro i j x hi hj
    obtain ⟨_,hx,coord,_⟩ := compat i j x hi hj
    change F j (z j x) = F i (z i x)
    rw [coord x hi hj hx]
    exact (glue i j x hi hj (z i x) hx).2.2
  · exact fun i x => ⟨norm_nonneg _,(est i).2.2.2.2.2.2.2.1 (z i x)⟩

#print axioms n6AtlasDbarNorm
end
end Q484.Projection
