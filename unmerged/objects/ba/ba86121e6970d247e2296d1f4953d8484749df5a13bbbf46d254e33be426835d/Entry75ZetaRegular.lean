import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal Filter
open scoped PeriodPair Topology
theorem entry75ZetaRegular (L : PeriodPair) :
    ∃ f : ℂ → ℂ, (∀ z ∉ L.lattice, f z = tracePeriodZeta L z - z⁻¹) ∧
      ∀ z : ℂ, z = 0 ∨ z ∉ L.lattice → DifferentiableAt ℂ f z := by
  classical
  let g := fun w : L.lattice => fun z : ℂ =>
    if w.val = 0 then 0 else traceNegativeZetaTerm w.val z
  have hs : HasSumLocallyUniformly g (fun z => ∑' w, g w z) := by
    refine L.hasSumLocallyUniformly_aux (u := fun r w => 2*r^2*‖w‖^(-3 : ℝ)) _
      (fun _ _ => (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr =>
      Filter.eventually_atTop.mpr ⟨2*r,?_⟩
    rintro _ h z hz l rfl
    dsimp [g]
    split_ifs
    · rw [norm_zero]; positivity
    exact trace_negative_zeta_bound r hr z hz l.val h
  refine ⟨fun z => -(∑' w, g w z), ?_, ?_⟩
  · intro z _
    have h : HasSum (fun w : L.lattice => g w z - traceNegativeZetaTerm w.val z)
        ((∑' w, g w z) - ∑' w : L.lattice, traceNegativeZetaTerm w.val z) :=
      hs.hasSum.sub (trace_negative_zeta_sum L).hasSum
    have he := h.tsum_eq.symm.trans (tsum_eq_single (0 : L.lattice) (by
      intro w hw
      have ne : w.val ≠ 0 := fun e => hw (Subtype.ext e)
      simp [g,ne,hw]))
    have h0 : g 0 z - traceNegativeZetaTerm (0 : L.lattice).val z = z⁻¹ := by
      simp [g,traceNegativeZetaTerm]
    have e := sub_eq_iff_eq_add.mp (he.trans h0)
    unfold tracePeriodZeta
    change -(∑' w, g w z) = _
    rw [e]
    ring
  · have hd : DifferentiableOn ℂ (fun z => ∑' w, g w z)
        ((L.lattice : Set ℂ) \ {0})ᶜ := by
      refine hs.hasSumLocallyUniformlyOn.differentiableOn
        (.of_forall fun s => .fun_sum fun i _ => ?_) L.isOpen_compl_lattice_sdiff
      intro z hz
      by_cases hi : i.val = 0
      · simp [g,hi,show i = 0 from Subtype.ext hi]
        exact differentiableWithinAt_const _
      have ne : z ≠ i.val := by
        rintro rfl
        exact hz ⟨i.property,hi⟩
      simpa only [g,if_neg hi] using
        (trace_negative_zeta_deriv i.val z ne).differentiableAt.differentiableWithinAt
          (s := ((L.lattice : Set ℂ) \ {0})ᶜ)
    intro z hz
    refine (hd.differentiableAt ((show IsOpen ((L.lattice : Set ℂ) \ {0})ᶜ from L.isOpen_compl_lattice_sdiff).mem_nhds ?_)).neg
    exact fun h => hz.elim (fun e => h.2 e) (fun ne => ne h.1)
#print axioms entry75ZetaRegular
end Q484.JointCrystal
