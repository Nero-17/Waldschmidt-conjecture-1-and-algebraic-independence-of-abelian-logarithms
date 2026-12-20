import Q484.SignedFull.RightContraction
import Q484.Tensor.SliceMatrix

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
noncomputable section
variable {I J V X F Z W Y : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (u : V → Option (MarkIndex I J))

def directionEndpoint (out : Word I J r → Matrix Y X F) : Matrix Y X F :=
  ∑ w, pureCoordinates (2*r) (direction I J F) w • out w

theorem slice_direction (ops : Z → Matrix X X (MvPolynomial V F)) (words : W → List Z)
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    C c * sliceMatrix ops words ((directionEndpoint r out).map C) (input.map C) l k =
    ∑ w, C c * sliceMatrix ops words ((out w).map C) (input.map C) l k *
      C (pureCoordinates (2*r) (direction I J F) w) := by
  simp only [sliceMatrix,Matrix.of_apply]
  generalize ((words l.1).map ops).prod * input.map (C : F →+* MvPolynomial V F) = B
  simp only [Matrix.mul_apply,Matrix.map_apply,directionEndpoint,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

set_option maxHeartbeats 600000 in
theorem ring_slice {U : Type} (φ : MvPolynomial V F →+* MvPolynomial U F)
    (hc : ∀ v : F, φ (C v) = C v) (ops : Z → Matrix X X (MvPolynomial V F)) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    φ (C c * sliceMatrix ops words (out.map C) (input.map C) l k) =
    C c * sliceMatrix (fun z => (ops z).map (φ)) words
      (out.map C) (input.map C) l k := by
  have fixed {A B : Type} (M : Matrix A B F) :
      (M.map (C : F →+* MvPolynomial V F)).map φ = M.map C := by
    ext i j : 1
    exact hc _
  rw [map_mul,hc]
  have h := sliceMatrix_map φ ops words (out.map C) (input.map C)
  rw [fixed, fixed] at h
  have hm := congrArg (fun M : Matrix (W × Y) Y (MvPolynomial U F) => M l k) h
  rw [Matrix.map_apply] at hm
  rw [hm]

theorem chart_slice (ops : Z → Matrix X X (MvPolynomial V F)) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    chartSubstitution row col scale u (C c * sliceMatrix ops words (out.map C) (input.map C) l k) =
    C c * sliceMatrix (fun z => (ops z).map (chartSubstitution row col scale u)) words
      (out.map C) (input.map C) l k := by
  let φ : MvPolynomial V F →+* MvPolynomial (MarkParam I J) F := (aeval (chartArgument row col scale
    (MvPolynomial.X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u)).toRingHom
  have hc (v : F) : φ (C v) = C v := by
    change aeval (chartArgument row col scale (MvPolynomial.X : MarkParam I J → MvPolynomial (MarkParam I J) F) ∘ u) (C v : MvPolynomial V F) = _
    rw [aeval_C]; rfl
  exact ring_slice φ hc ops words out input c l k

theorem right_slice_words (ops : Z → Matrix X X (MvPolynomial V F)) (words : W → List Z)
    (out : Word I J r → Matrix Y X F) (input : Matrix X Y F) (c : F) (l : W × Y) (k : Y) :
    let D := C c * sliceMatrix ops words ((directionEndpoint r out).map C) (input.map C) l k
    let T := fun w => C c * sliceMatrix (fun z => (ops z).map (chartSubstitution row col scale u))
      words ((out w).map C) (input.map C) l k
    chartWords r id (chartSubstitution row col scale u D) T = T := by
  intro D T
  refine chartWords_same r id _ T ?_
  rw [rename_id,AlgHom.id_apply,chart_slice row col scale u ops words (directionEndpoint r out)]
  exact slice_direction r _ words out input c l k

end
end Q484.HeightGrid
