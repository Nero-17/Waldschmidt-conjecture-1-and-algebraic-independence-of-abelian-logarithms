import Q484.MixedSlots.ThreeShiftDirection
import Q484.JointCrystal.Entry75AnalyticHalf

namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal
noncomputable section
set_option maxHeartbeats 2000000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])

def threeShiftPeriods (i : Fin 3) : Mat2 ℂ :=
  !![(d i).Λ (1,0), (d i).Λ (0,1);
     2 * tracePeriodZeta (threeShiftPair d hi i) ((d i).Λ (1,0) / 2),
     2 * tracePeriodZeta (threeShiftPair d hi i) ((d i).Λ (0,1) / 2)]

theorem threeShiftPeriods_row (i : Fin 3) :
    threeShiftPeriods d hi i 0 0 = (d i).Λ (1,0) ∧
    threeShiftPeriods d hi i 0 1 = (d i).Λ (0,1) := ⟨rfl,rfl⟩

theorem threeShiftPeriods_range (i : Fin 3) :
    Set.range (d i).Λ = ((threeShiftPair d hi i).lattice : Set ℂ) := by
  ext z
  constructor
  · rintro ⟨⟨m,n⟩,rfl⟩
    exact (threeShiftPair d hi i).mem_lattice.mpr ⟨m,n,(threeShiftLatticeLinear d i m n).symm⟩
  · intro h
    obtain ⟨m,n,he⟩ := (threeShiftPair d hi i).mem_lattice.mp h
    exact ⟨(m,n),(threeShiftLatticeLinear d i m n).trans he⟩

theorem threeShiftPeriods_shift (i : Fin 3) :
    ∃ η : ℤ × ℤ →+ ℂ,
      (∀ z, (d i).exp z ≠ 0 → ∀ x, tracePeriodZeta (threeShiftPair d hi i) (z + (d i).Λ x) =
        tracePeriodZeta (threeShiftPair d hi i) z + η x) ∧
      η (1,0) = threeShiftPeriods d hi i 1 0 ∧ η (0,1) = threeShiftPeriods d hi i 1 1 := by
  obtain ⟨η,_,shift,_⟩ := entry75PeriodZeta (d i).exp (d i).Λ (d i).exactness
    (threeShiftPair d hi i) (threeShiftPeriods_range d hi i)
  have hh := entry75HalfShift (d i).exp (d i).Λ η (d i).hinj (d i).exactness
    _ (trace_period_zeta_neg _) shift
  exact ⟨η,shift,hh (1,0) (by intro y h; have h' := congrArg Prod.fst h; change y.1+y.1=1 at h'; omega),
    hh (0,1) (by intro y h; have h' := congrArg Prod.snd h; change y.2+y.2=1 at h'; omega)⟩

theorem threeShiftPeriods_det (i : Fin 3) : (threeShiftPeriods d hi i).det ≠ 0 := by
  let a := (d i).Λ (1,0)
  let b := (d i).Λ (0,1)
  let pp := threeShiftPair d hi i
  have nz : (a/b).im ≠ 0 := by
    intro he
    have hb : b ≠ 0 := by simpa [b] using (hi i).ne_zero 1
    have ha : ((a/b).re : ℂ)*b = a := by
      have hh : ((a/b).re : ℂ) = a/b := by apply Complex.ext <;> simp [he]
      rw [hh,div_mul_cancel₀ _ hb]
    have hli : LinearIndependent ℝ ![a,b] := hi i
    have hh := Fintype.linearIndependent_iff.mp hli ![1,-(a/b).re] (by
      simp [Fin.sum_univ_two,Complex.real_smul,ha]) 0
    simpa using hh
  have ht : (2:ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Matrix.det_fin_two]
  change a * (2 * tracePeriodZeta pp (b / 2)) - b * (2 * tracePeriodZeta pp (a / 2)) ≠ 0
  rcases lt_or_gt_of_ne nz with hn|hp
  · let r : ℤ × ℤ →+ ℤ × ℤ :=
      { toFun := fun k => (-k.1,k.2)
        map_zero' := by simp
        map_add' := by intros; ext <;> simp [add_comm] }
    have hr : Function.Involutive r := by intro k; simp [r]
    have ran : Set.range ((d i).Λ.comp r) = Set.range (d i).Λ := by
      change Set.range ((d i).Λ ∘ r) = _
      rw [Set.range_comp,hr.surjective.range_eq,Set.image_univ]
    have ha : ((d i).Λ.comp r) (1,0) = -a := by
      change (d i).Λ (-(1:ℤ),0) = _
      simpa [a] using map_neg (d i).Λ ((1,0) : ℤ × ℤ)
    have hb : ((d i).Λ.comp r) (0,1) = b := by simp [r,b]
    have leg := entry75AnalyticHalf (d i).exp ((d i).Λ.comp r) ((d i).hinj.comp hr.injective)
      (by intro z; rw [ran]; exact (d i).exactness z) pp (ran.trans (threeShiftPeriods_range d hi i))
      (by rw [ha,hb,neg_div,Complex.neg_im]; exact neg_pos.mpr hn)
    rw [ha,hb,neg_div,trace_period_zeta_neg] at leg
    intro h
    apply ht
    linear_combination -4 * leg - h
  · have leg := entry75AnalyticHalf (d i).exp (d i).Λ (d i).hinj (d i).exactness pp
      (threeShiftPeriods_range d hi i) hp
    intro h
    apply ht
    unfold a b at h
    linear_combination -4 * leg + h

#print axioms threeShiftPeriods_det
#print axioms threeShiftPeriods_shift
end
end Q484.MixedSlots
