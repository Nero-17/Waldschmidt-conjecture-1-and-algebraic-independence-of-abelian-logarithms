import Q484.SignedFull.RightSlice
import Q484.Upper.PolyWordDegree
import Q484.Upper.PolyJoint
import Q484.AddChange.Linear
import Q484.AddChange.Multiply
import Q484.AddChange.LetterSum

namespace Q484.HeightGrid
open Q484.Local Q484.Upper Q484.AddChange Q484.Tensor MvPolynomial

variable {F X V Z W Y B : Type} [Field F] [Fintype X] [DecidableEq X]
    (ops : Z → Matrix X X (MvPolynomial V F)) (words : W → List Z)
    (out : B → Matrix Y X F) (input : Matrix X Y F) (c : F)
    {n d : ℕ} (hdeg : ∀ z i j, (ops z i j).totalDegree ≤ d)
    (hlen : ∀ w, (words w).length ≤ n)

include hdeg hlen in
theorem right_slice_degree (b : B) (l : W × Y) (k : Y) :
    (C c * sliceMatrix ops words ((out b).map C) (input.map C) l k).totalDegree ≤ n*d := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, sliceMatrix, Matrix.of_apply, Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply,totalDegree_C,zero_add,Matrix.mul_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [Matrix.map_apply,totalDegree_C,add_zero]
  exact (polyWordDegree ops (words l.1) hdeg i j).trans (Nat.mul_le_mul_right _ (hlen _))

variable [NumberField F] [Fintype V]

include hdeg hlen in
theorem right_slice_joint {H A D E : ℝ}
    (hop : jointEnvelope (fun z => ∃ t i j e, (ops t i j).coeff e = z) H)
    (ho : jointEnvelope (fun z => ∃ b i j, out b i j = z) A)
    (hi : jointEnvelope (fun z => ∃ i j, input i j = z) D)
    (hc : jointEnvelope (fun z => c = z) E) :
    jointEnvelope (fun z => ∃ b l k e,
      (C c * sliceMatrix ops words ((out b).map C) (input.map C) l k).coeff e = z)
      (n * (H + Real.log (max 1 (Fintype.card X : ℝ) * ((d : ℝ)+1)^Fintype.card V))
       + D + Real.log ((Fintype.card X : ℝ)+1) + A + Real.log ((Fintype.card X : ℝ)+1) + E) := by
  have h₁ := jointEnvelope_linear (X := X) (polyJoint ops n hdeg hop) hi (Fintype.card X)
  have h₂ := jointEnvelope_linear (X := X) h₁ ho (Fintype.card X)
  refine (jointEnvelope_multiply h₂ hc 1).mono ?_ (by simp)
  rintro _ ⟨b,l,k,e,rfl⟩
  rw [coeff_C_mul, mul_comm]
  refine Or.inr ⟨_,c,1,?_,rfl,le_rfl,by rw [pow_one]⟩
  have coeff_mul_C' (p : MvPolynomial V F) (z : F) :
      (p * C z).coeff e = p.coeff e * z := by rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [sliceMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.map_apply,
    MvPolynomial.coeff_sum,coeff_C_mul,coeff_mul_C']
  refine ⟨Finset.univ, fun i => ∑ j, (((words l.1).map ops).prod i j).coeff e * input j k,
    fun i => out b l.2 i, le_rfl, ?_, fun i _ => ⟨b,l.2,i,rfl⟩, ?_⟩
  · intro i _
    exact ⟨Finset.univ,fun j => (((words l.1).map ops).prod i j).coeff e,
      fun j => input j k,le_rfl,fun j _ => ⟨words l.1,hlen _,i,j,e,rfl⟩,
      fun j _ => ⟨j,k,rfl⟩,rfl⟩
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Q484.HeightGrid
