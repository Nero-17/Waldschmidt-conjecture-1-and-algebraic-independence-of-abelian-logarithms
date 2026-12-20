import Q484.SingleCrystal.ChainRootActualMarks
import Q484.HeightFull.MarkedIndependentOrder
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height.ComplexFactor Q484.Geometry Q484.AddSection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I A H E : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup H] [AddCommGroup E]

theorem chainRootActualMarkOrder (a : I → A) (m : ∀ i, upperMarks i → ℤ)
    (mark : ∀ i, upperMarks i → A) (hm : ∀ i j, mark i j = m i j • a j.val)
    (read : A →+ H) (ind : ∀ i, LinearIndependent ℤ (fun j => read (mark i j))) :
    ∀ i, addOrderOf (a i) = 0 := by
  intro i
  let j : upperMarks i := ⟨i,le_rfl⟩
  have nz : ∀ n : ℤ, n • read (mark i j) = 0 → n = 0 := by
    intro n hn
    exact ((linearIndependent_iff'.mp (ind i)) {j} (fun _ => n)
      (by simpa using hn) j (by simp))
  have hz : addOrderOf (a i) • a i = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  apply Int.ofNat_injective
  apply nz
  rw [← map_zsmul,hm,smul_comm]
  change read (m i j • ((addOrderOf (a i) : ℤ) • a i)) = 0
  rw [natCast_zsmul,hz,smul_zero,map_zero]

theorem chainRootActualProjectionOrder (π : I → E →+ A) (P₀ : E)
    (m : ∀ i, upperMarks i → ℤ) (mark : ∀ i, upperMarks i → A)
    (hm : ∀ i j, mark i j = m i j • π j.val P₀)
    (read : A →+ H) (ind : ∀ i, LinearIndependent ℤ (fun j => read (mark i j))) :
    ∀ i, addOrderOf (π i P₀) = 0 :=
  chainRootActualMarkOrder (fun i => π i P₀) m mark hm read ind

theorem ManyNodeVectorModel.chainRootActualGroundOrder {K : Type} [Field K] [NumberField K]
    (M : ManyNodeVectorModel K) (R : I → M.E.points)
    (m : ∀ i, upperMarks i → ℤ) (mark : ∀ i, upperMarks i → M.A.points)
    (hm : ∀ i j, mark i j = m i j • M.E.project _ (R j.val))
    (read : M.A.points →+ H) (ind : ∀ i, LinearIndependent ℤ (fun j => read (mark i j))) :
    ∀ i, addOrderOf (M.E.project _ (R i)) = 0 :=
  chainRootActualMarkOrder (fun i => M.E.project _ (R i)) m mark hm read ind
#print axioms chainRootActualProjectionOrder
#print axioms ManyNodeVectorModel.chainRootActualGroundOrder
end Q484.JointCrystal
