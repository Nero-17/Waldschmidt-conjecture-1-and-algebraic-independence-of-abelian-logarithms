import Q484.HeightFull.Rank61SingleWords
import Q484.HeightFull.Rank61SingleWordDeriv
import Q484.HeightFull.Rank61SingleSymbolic
namespace Q484.HeightGrid
open Q484.Readout Q484.Height Q484.Crystal MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem rank61SingleGroupJet {D d : ℕ} {V F A : Type} [Field F] [Fintype A]
    (π : Fin D → Fin d) (W : Fin D → A → MvPolynomial A (MvPolynomial V F))
    (q : MvPolynomial A (MvPolynomial V F)) (x : A → MvPolynomial V F)
    (k : Fin d → ℕ) :
    chosenSymbolicJet (fun i j => ∑ l, if π l = i then W l j else 0) q x k =
      ∑ l ∈ rank61Labels D (∑ i, k i) with rank61Push π l = k, chosenSymbolicJet W q x l := by
  let a := fun (n : ℕ) (w : Fin n → Fin D) =>
    C ((n.factorial : F)⁻¹) * eval x (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) w q)
  refine Eq.trans ?_ ((rank61SingleWords π (a (∑ i, k i)) k).trans ?_)
  · unfold chosenSymbolicJet
    apply congrArg (fun g : (Fin (∑ i, k i) → Fin d) → MvPolynomial V F => wordCoefficient g k)
    funext u
    rw [rank61SingleWordDeriv, map_sum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    have he : (∑ i, l i) = ∑ i, k i := by rw [← hw]; exact wordIndex_sum _
    change wordCoefficient (a _) l = wordCoefficient (a (∑ i, l i)) l
    rw [he]

#print axioms rank61SingleGroupJet
end
end Q484.HeightGrid