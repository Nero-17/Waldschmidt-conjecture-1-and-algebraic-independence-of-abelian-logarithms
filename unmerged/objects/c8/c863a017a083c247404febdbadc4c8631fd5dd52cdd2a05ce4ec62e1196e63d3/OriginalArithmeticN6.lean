import Q484.ExtensionsFull.GridArithmetic
import Q484.Upper.PolyWordEval
namespace Q484.Unnumbered20
open NumberField Q484.Smooth Q484.Criterion Q484.Tensor Q484.Upper MvPolynomial Q484.ExtensionsFull
open scoped Classical
set_option maxHeartbeats 3000000

theorem originalArithmeticN6 {F I J Ξ : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] {n L : ℕ} {W C₀ D M : ℝ}
    (x : ℝ) (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (letters : Ξ → Matrix I I F) (digitsOf : Fin n × Bool → ℤ → List Ξ)
    (out : Matrix J I F) (input : Matrix I J F)
    (R E : Ideal (𝓞 F)) (hR : R ≠ ⊥) (hE : E ≠ ⊥)
    (dw : ∀ t k, IdealClears R (w t k)) (dc : ∀ t i j, IdealClears (R^2) (c t i j))
    (do₀ : ∀ i j, IdealClears R (out i j)) (di : ∀ i j, IdealClears R (input i j))
    (de : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      IdealClears E (letters q i j))
    (hw : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, ‖τ (w t k)‖ ≤ W)
    (hc : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t i j, ‖τ (c t i j)‖ ≤ C₀)
    (ho : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (out i j)‖ ≤ D)
    (hi : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (input i j)‖ ≤ D)
    (hlen : ∀ t k, k ∈ waveIndices x → (digitsOf t (u t k)).length ≤ L)
    (he : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      ‖τ (letters q i j)‖ ≤ M)
    (hW : 0 ≤ W) (hC : 0 ≤ C₀) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    let ops := fun t => (∑ k ∈ waveIndices x, w t k • ((digitsOf t (u t k)).map letters).prod) + c t
    let B := (Fintype.card I : ℝ)^(n+1) * D^2 *
      (((waveIndices x).card : ℝ) * (W * (1 + (Fintype.card I : ℝ)*M)^L) + C₀)^n
    let G := R * ((R^2 * E^L)^n * R)
    let cost := (2 * normalizedLogNorm R + n * (2 * normalizedLogNorm R +
      normalizedLogNorm (E^L))) / Real.log 2 + Real.logb 2 (max 1 B)
    let sample := sliceMatrix ops word out input
    G ≠ ⊥ ∧ normalizedLogNorm G / Real.log 2 ≤ cost ∧
      (∀ i j, IdealClears G (sample i j)) ∧
      ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖τ (sample i j)‖) ≤ cost := by
  intro ops B G cost sample
  let m := fun q => (letters q).map (C : F →+* MvPolynomial Unit F)
  let z := fun _ : Unit => (0 : F)
  have e (l : List Ξ) : (l.map m).prod.map (eval z) = (l.map letters).prod := by
    rw [polyWordMap]
    have h : (fun q => (m q).map (eval z)) = letters := by
      funext q
      ext i j : 1
      simp [m]
    rw [h]
  let p := fun t => (∑ k ∈ waveIndices x, (C (w t k) : MvPolynomial Unit F) •
    ((digitsOf t (u t k)).map m).prod) + (c t).map C
  have ep : (fun t => (p t).map (eval z)) = ops := by
    funext t
    ext i j : 1
    have heq (l : List Ξ) : eval z ((l.map m).prod i j) = (l.map letters).prod i j :=
      congrArg (fun M => M i j) (e l)
    simp only [p,ops,Matrix.map_apply,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,
      smul_eq_mul,map_add,map_sum,map_mul,eval_C,heq]
  have h := gridArithmetic (L := L) (d := 0) (M := M) (gridBound := 0)
    x u w c m digitsOf out input R E hR hE dw dc do₀ di
    (by
      intro t k hk q hq i j a
      simp only [m,Matrix.map_apply,coeff_C]
      split
      · exact de t k hk q hq i j
      · exact fun _ _ => ⟨0,by simp⟩)
    hw hc ho hi hlen
    (by
      intro τ t k hk q hq i j
      simp only [m,Matrix.map_apply,totalDegree_C,le_refl,true_and]
      rw [Finset.sum_eq_single 0]
      · simpa using he τ t k hk q hq i j
      · intro a _ ha
        simp [coeff_C,ha,Ne.symm ha]
      · intro ha
        simp only [notMem_support_iff] at ha
        rw [ha,map_zero,norm_zero])
    hW hC hD hM (fun _ => 0) (by simp)
  have out' : (out.map (C : F →+* MvPolynomial Unit F)).map (eval z) = out := by ext; simp
  have in' : (input.map (C : F →+* MvPolynomial Unit F)).map (eval z) = input := by ext; simp
  have eq : (sliceMatrix p word (out.map C) (input.map C)).map (eval z) = sample := by
    rw [sliceMatrix_map,out',in',ep]
  simp only [Nat.mul_zero,pow_zero,mul_one,Int.cast_zero] at h
  unfold z p at eq
  rw [eq] at h
  exact h
#print axioms originalArithmeticN6
end Q484.Unnumbered20
