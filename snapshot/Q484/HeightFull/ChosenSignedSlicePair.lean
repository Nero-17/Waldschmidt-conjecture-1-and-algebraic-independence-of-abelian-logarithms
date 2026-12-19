import Q484.HeightFull.ChosenSignedSliceError
namespace Q484.JointCrystal
open Q484.Tensor MvPolynomial
variable {F K E V Z W X Y : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X]

theorem chosenSignedSlicePair (σ : F →+* K) (x : V → K)
    (raw : Z → Matrix X X F) (op : Z → Matrix X X (MvPolynomial V F))
    (words : W → List Z) (out : Matrix Y X F) (input : Matrix X Y F)
    {n : ℕ} {M P bound : ℝ} (hM : 0 ≤ M) (hb : 1 ≤ bound)
    (budget : M*((n:ℝ)+1) ≤ 10*P) (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ (raw z i j))
      (eval x (MvPolynomial.map σ (op z i j))))
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ (2:ℝ)^M)
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^M) :
    let D := sliceMatrix op words (out.map C) (input.map C)
    let endpoint := sliceMatrix raw words out input
    ∀ i j, ‖σ (endpoint i j)‖ ≤ ((2:ℝ)^M)^(n+2) ∧
      ‖σ (endpoint i j) - eval x (MvPolynomial.map σ (D i j))‖ ≤
      (2:ℝ)^(-30*P)*bound := by
  intro D endpoint i j
  refine ⟨?_,chosenSignedSliceError σ (RingHom.id K) x raw op words out input hM hb budget hlen hop ho hi i j⟩
  have hp := slicePair (K:=K) IsUltrametricDist.norm_add_le_max
    (fun z => (raw z).map σ) (fun z => (op z).map (MvPolynomial.map σ)) words
    (out.map σ) (input.map σ) x (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hM)
    (by positivity : 0 ≤ (2:ℝ)^(-40*P)) hlen hop ho hi i j
  rw [← sliceMatrix_map] at hp
  exact hp.1
#print axioms chosenSignedSlicePair
end Q484.JointCrystal

