import Q484.Tensor.SlicePair

namespace Q484.JointCrystal
open Q484.Tensor MvPolynomial
variable {F K E V Z W X Y : Type} [Field F] [Field K] [NormedField E] [IsUltrametricDist E]
    [Fintype X] [DecidableEq X]

theorem chosenSignedSliceError (σ : F →+* K) (τ : K →+* E) (x : V → K)
    (raw : Z → Matrix X X F) (op : Z → Matrix X X (MvPolynomial V F))
    (words : W → List Z) (out : Matrix Y X F) (input : Matrix X Y F)
    {n : ℕ} {M P bound : ℝ} (hM : 0 ≤ M) (hb : 1 ≤ bound)
    (budget : M*((n:ℝ)+1) ≤ 10*P) (hlen : ∀ w, (words w).length ≤ n)
    (hop : ∀ z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (τ (σ (raw z i j)))
      (τ (eval x (MvPolynomial.map σ (op z i j)))))
    (ho : ∀ i j, ‖τ (σ (out i j))‖ ≤ (2:ℝ)^M)
    (hi : ∀ i j, ‖τ (σ (input i j))‖ ≤ (2:ℝ)^M) :
    let D := sliceMatrix op words (out.map C) (input.map C)
    let endpoint := sliceMatrix raw words out input
    ∀ i j, ‖τ (σ (endpoint i j)) - τ (eval x (MvPolynomial.map σ (D i j)))‖ ≤
      (2:ℝ)^(-30*P)*bound := by
  intro D endpoint i j
  let ρ := τ.comp σ
  let ev := τ.comp ((eval x).comp (MvPolynomial.map σ))
  let ψ : MvPolynomial V F →+* MvPolynomial Unit E := C.comp ev
  have left : (out.map C).map ψ = (out.map ρ).map C := by
    ext a b : 1
    simp only [Matrix.map_apply,ψ,ev,ρ,RingHom.comp_apply,MvPolynomial.map_C,eval_C]
  have right : (input.map C).map ψ = (input.map ρ).map C := by
    ext a b : 1
    simp only [Matrix.map_apply,ψ,ev,ρ,RingHom.comp_apply,MvPolynomial.map_C,eval_C]
  have hp := slicePair (K:=E) IsUltrametricDist.norm_add_le_max
    (fun z => (raw z).map ρ) (fun z => (op z).map ψ) words (out.map ρ) (input.map ρ)
    (fun _ => 0) (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hM)
    (by positivity : 0 ≤ (2:ℝ)^(-40*P)) hlen
    (fun z a b => by
      change localPair _ _ (τ (σ (raw z a b))) (eval _ (C (ev (op z a b))))
      rw [eval_C]
      exact hop z a b) ho hi i j
  rw [← left,← right,← sliceMatrix_map,← sliceMatrix_map] at hp
  have h := hp.2.2
  change ‖ρ (endpoint i j) - eval _ (C (ev (D i j)))‖ ≤ _ at h
  rw [eval_C] at h
  refine h.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) hb))
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith
#print axioms chosenSignedSliceError
end Q484.JointCrystal

