import Q484.MixedFull.DivisionPhysicalBox
import Q484.SignedFull.SplitSignedModel
namespace Q484.CrystalFull
open Q484.Mixed Q484.Arch Q484.FourierCut Q484.Smooth Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 3300000
variable {d N J m L R b : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)

theorem many_arithmetic_register_mode (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (M V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (u : Fin d → ℤ) (hu : u ∈ retainedModes d L)
    (A D E : Matrix X X ℂ) {δ ε W : ℝ} (hd : 0 ≤ δ)
    (herr : ∀ i j, ‖E i j‖ ≤ δ) (hε : (Fintype.card X:ℝ)*δ ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d ≤ W)
    (hrank : D.rank * R^31 ≤ b * Fintype.card X) :
    let point := fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd))
    let v := symbolDirections M
    let basis := signedColumns J point v (frequency (N := N) (fun i : JetIndex d J => i.val))
    A = globalShiftLetter J (fun y => realPhase (point y) u) (complexSymbol v axisFrequency u) + D + E →
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (A - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+b) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  intro point v basis h
  obtain ⟨U,hi,_⟩ := divisionInverse J g M V hVM
  change U * basis = 1 at hi
  let ν := fun i : JetIndex d J => i.val
  have hν : Function.Injective ν := Subtype.val_injective
  let T := globalShiftLetter J (fun y => realPhase (point y) u) (complexSymbol v axisFrequency u)
  let c := fun a : Fin d → ℤ => if a = u then (1:ℂ) else 0
  have hc (a) : ‖c a‖ ≤ (2:ℝ)^0 := by unfold c; split <;> simp
  have hshift : ∀ x ∉ boxBad (JetIndex d J) d (axisBad N L R), ∀ y,
      (U * T * basis) y x = (∑ a ∈ retainedModes d L, c a • modeMatrix (frequency ν) a) y x := by
    intro x hx y
    obtain ⟨j,hj⟩ := interior_shift ν hl hr hn x hx u hu
    have hcol : (U * T * basis) y x = (1 : Matrix I I ℂ) y j := by
      rw [Matrix.mul_assoc, ← hi, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (U y i * ·) (signedModeColumn J point v (frequency ν) u x j hj i)
    rw [hcol,Finset.sum_eq_single_of_mem u hu]
    · simp only [c,if_true,one_smul,Matrix.one_apply,modeMatrix,Matrix.of_apply,← hj,
        (frequency_injective ν hν).eq_iff]
    · intro a _ hne
      simp [c,hne]
  obtain ⟨B,hdiag,hbound,hmB,_⟩ := retained_localization ν hν hl hr hn hm c hc (U * T * basis) hshift
  refine ⟨U,E,B,U * (A - E) * basis - B,hi,by abel,hdiag,?_,
    (jetMatrix_opNorm_le E hd herr).trans hε,hmB.trans (by simpa using hW)⟩
  have hcard : Fintype.card I = Fintype.card X := by
    rw [Fintype.card_prod,Fintype.card_prod]
    congr 1
    exact Fintype.card_congr (frequencyEquiv (fun x : G => x.toAdd)
      ⟨fun _ _ h => congrArg Multiplicative.ofAdd h, fun y => ⟨Multiplicative.ofAdd y,rfl⟩⟩).symm
  change A = T + D + E at h
  rw [show U * (A - E) * basis - B = (U*T*basis-B) + U*D*basis by
    rw [h,add_sub_cancel_right,Matrix.mul_add,Matrix.add_mul]; abel]
  rw [Nat.add_mul]
  refine (Nat.mul_le_mul_right _ (Q484.Tensor.rankSumBound _ _)).trans ?_
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · rw [← hcard]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by decide : 31 ≤ 40))).trans hbound
  exact (Nat.mul_le_mul_right _ ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))).trans hrank

#print axioms many_arithmetic_register_mode
end Q484.CrystalFull

