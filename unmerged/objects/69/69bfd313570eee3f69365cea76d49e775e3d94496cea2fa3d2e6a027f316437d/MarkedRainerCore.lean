
import Q484.HeightComplex.ContourOrbitReps
import Q484.HeightComplex.MarkedCircleDiff
namespace Q484.Height.FW
open Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

/-- Rainer 8.12 for H(t)dt on the compact torus, with a finite set
of distinct representatives. Each singularity is isolated. -/
def RainerTotalCore (res : (ℂ → ℂ) → ℂ → ℂ) (P : Periods) : Prop :=
  ∀ (U : Finset ℂ) (H : ℂ → ℂ),
    (∀ x ∈ U, ∀ y ∈ U, ∀ k, x-y = period P k → x=y) →
    (∀ x, offMarks P U x → AnalyticAt ℂ H x) →
    (∀ k x, offMarks P U x → H (x + period P k) = H x) →
    (∀ x ∈ U, ∀ᶠ t in 𝓝[≠] x, AnalyticAt ℂ H t) ∧
    (∑ x ∈ U, res H x) = 0

/-- Laurent coefficient formula (8.6), on any ordinary punctured closed disc. -/
def RainerCircleCore (res : (ℂ → ℂ) → ℂ → ℂ) : Prop :=
  ∀ (H : ℂ → ℂ) (x : ℂ) (r : ℝ), 0 < r →
    (∀ t, t ≠ x → ‖t-x‖ ≤ r → AnalyticAt ℂ H t) →
    res H x = (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegral H x r

variable {P : Periods} {S : Finset ℂ} {r : ℝ} {F : ℂ → ℂ} {z c : ℂ}

theorem extraLimit (h : extraPole P S r F z c) (x : ℂ) (hx : offMarks P S x) :
    Tendsto (fun t => (t-x)*F t) (𝓝[≠] x)
      (𝓝 (if offOrbit P z x then 0 else c)) := by
  split
  next ho =>
    have ht : Tendsto (fun t : ℂ => t-x) (𝓝[≠] x) (𝓝 (x-x)) :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    have hf : Tendsto F (𝓝[≠] x) (𝓝 (F x)) :=
      (h.2.1 x hx ho).continuousAt.continuousWithinAt
    simpa using ht.mul hf
  next ho =>
    unfold offOrbit at ho
    push Not at ho
    obtain ⟨k,hk⟩ := ho
    exact h.2.2 x hx k hk

theorem torusResidues_of_rainerCore {res : (ℂ → ℂ) → ℂ → ℂ}
    (markedSimpleResidue : ∀ (F : ℂ → ℂ) (x c : ℂ),
      (∀ᶠ t in 𝓝[≠] x, AnalyticAt ℂ F t) →
      Tendsto (fun t => (t-x)*F t) (𝓝[≠] x) (𝓝 c) → res F x = c)
    (ht : RainerTotalCore res P) (hc : RainerCircleCore res) :
    TorusResidues P := by
  intro S r hr hd F G z w c d hf hg hp
  obtain ⟨T,ha,hu,ho,hc₁,hd₁⟩ := extraRepresentatives hr hf hg
  have tx (x : ℂ) (hx : x ∈ T) : offMarks P S x := by
    intro u h k e
    have b := ha x hx u h k
    rw [e,sub_self,norm_zero] at b
    linarith
  have rev (x y : ℂ) (k : ℤ × ℤ) (e : x-y = period P k) :
      y-x = period P (-k) := by
    rw [← neg_sub, e]
    simp [period, add_comm]
  have pair (x : ℂ) (hx : x ∈ S ∪ T) (y : ℂ) (hy : y ∈ S ∪ T)
      (k : ℤ × ℤ) (e : x-y = period P k) : x = y := by
    rcases Finset.mem_union.mp hx with a|a <;> rcases Finset.mem_union.mp hy with b|b
    · by_contra h
      have lt := hd x a y b k (.inl h)
      rw [e,sub_self,norm_zero] at lt
      linarith
    · exact False.elim (tx y b x a (-k) (rev x y k e))
    · exact False.elim (tx x a y b k e)
    · exact hu x a y b k e
  have left (x : ℂ) (h : offMarks P (S ∪ T) x) : offMarks P S x :=
    fun u a => h u (Finset.mem_union_left _ a)
  have both (x : ℂ) (h : offMarks P (S ∪ T) x) :=
    ho x (left x h) (fun u a => h u (Finset.mem_union_right _ a))
  let H := fun t => F t - G t
  have reg (x : ℂ) (h : offMarks P (S ∪ T) x) : AnalyticAt ℂ H x :=
    (hf.2.1 x (left x h) (both x h).1).sub (hg.2.1 x (left x h) (both x h).2)
  obtain ⟨isol,total⟩ := ht (S ∪ T) H pair reg
    (fun k x h => hp k x (left x h) (both x h).1 (both x h).2)
  have dis : Disjoint S T := Finset.disjoint_left.mpr (fun {x} a b =>
    tx x b x a 0 (by simp [period]))
  rw [Finset.sum_union dis] at total
  have et : (∑ x ∈ T, res H x) = c - d := by
    conv => rhs; rw [← hc₁, ← hd₁, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    apply markedSimpleResidue H x _ (isol x (Finset.mem_union_right _ hx))
    simp only [H,mul_sub]
    exact (extraLimit hf x (tx x hx)).sub (extraLimit hg x (tx x hx))
  rw [et] at total
  suffices m : (∑ u ∈ S, res H u) = d - c by
    rw [← m]
    apply Finset.sum_congr rfl
    intro u hu₀
    have regDisc (t : ℂ) (hne : t ≠ u) (hb : ‖t-u‖ ≤ r) : AnalyticAt ℂ H t := by
      apply reg
      intro v hv k e
      rcases Finset.mem_union.mp hv with a|a
      · by_cases b : u ≠ v ∨ k ≠ 0
        · have lt := hd u hu₀ v a k b
          rw [← e,show u-v-(t-v) = -(t-u) by ring,norm_neg] at lt
          linarith
        push Not at b
        obtain ⟨rfl,rfl⟩ := b
        exact hne (sub_eq_zero.mp (by simpa [period] using e))
      · have lt := ha v a u hu₀ (-k)
        rw [← rev t v k e,show v-u-(v-t) = t-u by ring] at lt
        linarith
    rw [hc H u r hr regDisc,show circleIntegral H u r = _ from markedCircleDiff hr hd hf hg u hu₀,
      smul_sub]
  linear_combination total
#print axioms torusResidues_of_rainerCore
end
end Q484.Height.FW

