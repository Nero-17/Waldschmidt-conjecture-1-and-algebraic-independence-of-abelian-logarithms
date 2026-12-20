import Q484.MixedSlots.ThreeGridDirectionN6
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N D : ℕ} [NeZero N] {ι : Type} {E : ι → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  (slot : ι → Fin 2 ↪ Fin D)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
open Q484.FourierCut Q484.Smooth Q484.Arch Q484.Mixed Q484.Local

open Matrix MvPolynomial
open scoped Classical

def threeGridScalarTangentN6 : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of (fun a l =>
    if h : ∃ p : ι × Fin 2, slot p.1 p.2 = a then
      (2 * (Real.pi : ℂ) * Complex.I) *
      ∑ k : Fin 2, (threeGridPeriodN6 d hi h.choose.1)⁻¹ h.choose.2 k *
        (if l = slot h.choose.1 k then 1 else 0)
    else if l = a then 2 * (Real.pi : ℂ) * Complex.I else 0)

theorem threeGridDirectionScalarN6 [Algebra K ℂ] {Vars : Type}
    (disj : Function.Injective (fun p : ι × Fin 2 => slot p.1 p.2))
    (matrix : Matrix (Fin D) (Fin D) (MvPolynomial Vars K)) (x : Vars → ℤ) :
    let ev := eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))
    let M := (threeGridScalarTangentN6 d slot hi * matrix.map ev)ᵀ
    (∀ i l, threeGridManyZN6 d e slot i (symbolDirections M l) = ev (matrix (slot i 0) l)) ∧
    (∀ i l, threeGridManyWN6 d e slot hi i (symbolDirections M l) = ev (matrix (slot i 1) l)) := by
  intro ev M
  have tau : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have row (i : ι) (a l : Fin D) (k : Fin 2) (ha : slot i k = a) :
      threeGridScalarTangentN6 d slot hi a l = (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ b : Fin 2, (threeGridPeriodN6 d hi i)⁻¹ k b * (if l = slot i b then 1 else 0) := by
    have h : ∃ p : ι × Fin 2, slot p.1 p.2 = a := ⟨(i,k),ha⟩
    have eq : h.choose = (i,k) := disj (h.choose_spec.trans ha.symm)
    rw [threeGridScalarTangentN6,Matrix.of_apply,dif_pos h,eq]
  have pull (i : ι) (l : Fin D) :
      (fun k => symbolDirections M l (slot i k)) =
        ((threeGridPeriodN6 d hi i)⁻¹).mulVec (fun k => ev (matrix (slot i k) l)) := by
    funext k
    simp only [symbolDirections,M,transpose_apply,Matrix.mul_apply,row i _ _ k rfl,Matrix.map_apply]
    simp only [mul_assoc (2 * (Real.pi : ℂ) * Complex.I),← Finset.mul_sum]
    rw [mul_div_cancel_left₀ _ tau]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Matrix.mulVec,dotProduct]
  have back (i : ι) (l : Fin D) :
      (threeGridPeriodN6 d hi i).mulVec (fun k => symbolDirections M l (slot i k)) =
        fun k => ev (matrix (slot i k) l) := by
    have hn : (threeGridPeriodN6 d hi i).det ≠ 0 :=
      threeShiftPeriods_det (E := fun _ => E i) (fun _ => d i) (fun _ => hi i) 0
    rw [pull,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  constructor
  · intro i l
    refine Eq.trans ?_ (congrFun (back i l) 0)
    simp only [threeGridManyZN6,LinearMap.comp_apply,threeShiftArgument,threeGridManyPullN6,
      LinearMap.coe_mk,AddHom.coe_mk,Equiv.apply_symm_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    change _ = (d i).Λ (1,0) * _ + (d i).Λ (0,1) * _
    ring
  · intro i l
    refine Eq.trans ?_ (congrFun (back i l) 1)
    have h := threeShiftComplex_vec e
      (threeShiftPeriods (E := fun _ => E i) (fun _ => d i) (fun _ => hi i))
      (threeGridManyPullN6 e slot i (symbolDirections M l)) 0 1
    refine h.trans ?_
    simp only [threeGridManyPullN6,LinearMap.coe_mk,AddHom.coe_mk,Equiv.apply_symm_apply]
    rfl
theorem threeGridScalarRowN6 (a : Fin D) (ha : ¬ ∃ p : ι × Fin 2, slot p.1 p.2 = a)
    (B : Matrix (Fin D) (Fin D) ℂ) (l : Fin D) :
    symbolDirections (threeGridScalarTangentN6 d slot hi * B)ᵀ l a = B a l := by
  have tau : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [symbolDirections,transpose_apply,Matrix.mul_apply]
  simp only [threeGridScalarTangentN6,Matrix.of_apply,dif_neg ha,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_div_cancel_left₀ _ tau]

#print axioms threeGridScalarRowN6
#print axioms threeGridDirectionScalarN6
end
end Q484.ChartPhysical


