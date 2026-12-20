import Q484.HeightFull.Rank61SinglePsiSum
import Q484.HeightFull.Rank61SinglePhysicalRows
import Q484.PositiveSection.ZeroWordEval

namespace Q484.HeightGrid
open Q484.Readout Q484.PositiveSection Q484.Local Q484.Height Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
variable {D d : ℕ} {A F V : Type} [Field F] [CharZero F] [Fintype A]

theorem singleLetterSum83 (π : Fin D → Fin d) (W : Fin D → A → MvPolynomial A F)
    (pt : A → F) (axis : V → MvPolynomial A F) (p : MvPolynomial V F) (k : Fin d → ℕ) :
    letterCoeff p (fun j => algebraicJet (fun i => hjetField (rank61SingleFields π W) i)
      (eval pt) (axis j)) k =
      ∑ l ∈ rank61Labels D (∑ i, k i) with rank61Push π l = k,
        letterCoeff p (fun j => algebraicJet (fun i => hjetField W i) (eval pt) (axis j)) l := by
  have he : ⇑(aeval pt : MvPolynomial A F →ₐ[F] F) = ⇑(eval pt) := by
    have hh : (aeval pt : MvPolynomial A F →ₐ[F] F).toRingHom = eval pt := by ext <;> simp
    exact funext fun z => DFunLike.congr_fun hh z
  have hz {b : ℕ} (U : Fin b → A → MvPolynomial A F) :
      letterCoeff p (fun j => algebraicJet (fun i => hjetField U i) (eval pt) (axis j)) =
      algebraicJet (fun i z => ∑ j, U i j * pderiv j z) (eval pt) (aeval axis p) := by
    have h : (fun i => ⇑(hjetField U i)) = (fun i z => ∑ j, U i j * pderiv j z) := by
      funext i z
      exact hjetField_apply U i z
    have h₀ := zeroWordJet (hjetField U) (aeval pt) axis p
    rw [he] at h₀
    rw [← h]
    exact h₀.symm
  rw [hz, hz W]
  let a := fun (n : ℕ) (w : Fin n → Fin D) =>
    eval pt (wordDeriv (fun i z => ∑ j, W i j * pderiv j z) w (aeval axis p)) / (n.factorial : F)
  refine Eq.trans ?_ ((rank61SingleWords π (a (∑ i, k i)) k).trans ?_)
  · unfold algebraicJet rank61SingleFields
    apply congrArg (fun g : (Fin (∑ i, k i) → Fin d) → F => wordCoefficient g k)
    funext u
    rw [rank61SingleWordDeriv, map_sum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    have heq : (∑ i, l i) = ∑ i, k i := by rw [← hw]; exact wordIndex_sum _
    change wordCoefficient (a _) l = wordCoefficient (a (∑ i, l i)) l
    rw [heq]

#print axioms singleLetterSum83
end Q484.HeightGrid
