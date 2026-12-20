import Q484.Crystal.TracePeriodPrimitive
namespace Q484.Height.FW
open Q484.Crystal
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem diskFinite (p : PeriodPair) (t : Finset p.lattice) (z : ℂ) (hz : z ∉ p.lattice) :
    HasDerivAt (fun u : ℂ => ∏ w ∈ t, (1-u/w.val))
      ((∑ w ∈ t, (z-w.val)⁻¹) * ∏ w ∈ t, (1-z/w.val)) z ∨ (0 : p.lattice) ∈ t := by
  induction t using Finset.induction_on with
  | empty => left; simpa using (hasDerivAt_const z (1:ℂ))
  | @insert a t ha ih =>
    by_cases h : a = 0
    · right; simp [h]
    rcases ih with ih | ih
    · left
      have hn : a.val ≠ 0 := fun e => h (Subtype.ext e)
      have ne : z-a.val ≠ 0 := sub_ne_zero.mpr (fun e => hz (e.symm ▸ a.property))
      simp only [Finset.prod_insert ha, Finset.sum_insert ha]
      have hd := (((hasDerivAt_id' z).div_const a.val).const_sub 1).mul ih
      convert hd using 1
      field_simp
      ring
    · right; exact Finset.mem_insert_of_mem ih

theorem chainSigmaDiskProduct (p : PeriodPair) (r : ℝ) (hr : 0 < r)
    (s : Finset p.lattice) (hs : ∀ w : p.lattice, ‖w.val‖ < r ↔ w ∈ s)
    (H : ℂ → ℂ) (hd : DifferentiableOn ℂ H (Metric.ball 0 r)) (h0 : H 0 = 0)
    (hder : ∀ z ∈ Metric.ball (0:ℂ) r, z ∉ p.lattice →
      deriv H z = tracePeriodZeta p z - ∑ w ∈ s, (z-w.val)⁻¹) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S (Metric.ball 0 r) ∧ deriv S 0 = 1 ∧
      (∀ z ∈ Metric.ball (0:ℂ) r, S z = 0 ↔ z ∈ p.lattice) ∧
      ∀ z ∈ Metric.ball (0:ℂ) r, z ∉ p.lattice → deriv S z = tracePeriodZeta p z * S z := by
  let t := s.erase 0
  let P := fun z : ℂ => ∏ w ∈ t, (1-z/w.val)
  have hp : Differentiable ℂ P := by unfold P; fun_prop
  have hmem : (0 : p.lattice) ∈ s := (hs _).mp (by simpa using hr)
  have diff (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) r) :=
    hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  refine ⟨fun z => z * P z * Complex.exp (H z),?_,?_,?_,?_⟩
  · intro z hz
    exact ((((hasDerivAt_id' z).differentiableAt.mul (hp z)).mul (diff z hz).cexp)).differentiableWithinAt
  · have h := (((hasDerivAt_id' (0:ℂ)).mul (hp 0).hasDerivAt).mul
      (diff 0 (Metric.mem_ball_self hr)).hasDerivAt.cexp).deriv
    simpa [P,h0] using! h
  · intro z hz
    simp only [mul_eq_zero,Complex.exp_ne_zero,or_false,P,Finset.prod_eq_zero_iff]
    constructor
    · rintro (rfl | ⟨w,hw,h⟩)
      · exact p.lattice.zero_mem
      have hn : w.val ≠ 0 := fun e => (Finset.mem_erase.mp hw).1 (Subtype.ext e)
      have e : z = w.val := (div_eq_one_iff_eq hn).mp (sub_eq_zero.mp h).symm
      exact e.symm ▸ w.property
    · intro hm
      by_cases h : z = 0
      · exact Or.inl h
      right
      refine ⟨⟨z,hm⟩,Finset.mem_erase.mpr ⟨fun e => h (congrArg Subtype.val e),
        (hs _).mp (by simpa using hz)⟩,?_⟩
      exact sub_eq_zero.mpr (div_self h).symm
  · intro z hz hm
    have hn : z ≠ 0 := fun e => hm (e.symm ▸ p.lattice.zero_mem)
    have dp := (diskFinite p t z hm).resolve_right (Finset.notMem_erase _ _)
    have eq : ∑ w ∈ s, (z-w.val)⁻¹ = (∑ w ∈ t, (z-w.val)⁻¹) + z⁻¹ := by
      simpa [t] using (Finset.sum_erase_add _ (fun w : p.lattice => (z-w.val)⁻¹) hmem).symm
    have e := (((hasDerivAt_id' z).mul dp).mul (diff z hz).hasDerivAt.cexp).deriv
    refine e.trans ?_
    unfold P
    simp only [Pi.mul_apply,hder z hz hm,eq]
    field_simp
    ring
#print axioms chainSigmaDiskProduct
end Q484.Height.FW
