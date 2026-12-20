import Q484.General.PerturbedFiber
import Q484.General.PermutedFiber
import Q484.General.DiscardRank
import Q484.SingleCrystal.DyadicStreamLetters

namespace Q484.SingleCrystal
open Q484.General Q484.Local Q484.Upper Q484.Smooth Q484.Compression Q484.Tensor Q484.Readout
open NumberField MvPolynomial
open scoped Classical
set_option maxHeartbeats 2400000

theorem streamFiber {K L Ξ Z X V : Type} [Field K] [NumberField K] [Field L]
    [Algebra L K] [Algebra L ℂ] [Fintype X] [DecidableEq X]
    (places : Finset (Ideal (𝓞 K))) (P : ↥places → Z → Matrix X X (MvPolynomial V K))
    {k s m₂ size : ℕ} (expand : Ξ → List Z) (hl : ∀ a, (expand a).length ≤ k)
    (encode : Fin s × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    {Y A I : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I]
    {U r₁ : ℕ} {x bound B₁ b₁ α : ℝ}
    (hstage : 1 ≤ U) (hsize : Fintype.card A * Fintype.card I * Fintype.card Y ≤ 2^U)
    (π : ↥places → Equiv.Perm X) (loss : ℕ)
    (base : ↥places → (V → Fin size) → Z → Matrix X X K)
    (hd : ∀ v (node : V → Fin size) j, (((P v j).map (eval (fun i => ((node i).val : K)))) -
      waveShear (π v) (base v node j)).rank ≤ loss)
    (fiber : ∀ v node (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => ((expand l).map (base v node)).prod) φ.toRingHom encode Y A I U
        (r₁ + (waveIndices x).card * (k * (3 * 2^k) * (k*loss))) x bound B₁ b₁ α) :
    let polyL := fun w a => ((expand a).map (P w)).prod
    ∀ v ∈ places, ∀ (node : V → Fin size) (φ : K →ₐ[L] ℂ),
      OrbitFiber (m₂:=m₂) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : K))))
        φ.toRingHom encode Y A I U r₁ x bound B₁ b₁ α := by
  intro polyL v hv node φ
  let w : ↥places := ⟨v,hv⟩
  have hw : 0 < (waveIndices x).card := by simp [waveIndices]
  have hvol : (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹ ≤ ((2^(U^2):ℕ):ℝ) := by
    have hs : (1:ℝ) ≤ U := by exact_mod_cast hstage
    refine (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hs))).trans ?_
    exact_mod_cast hsize.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith only [hstage] : U ≤ U^2))
  refine perturbed_fiber _ (k*loss) ?_ hw hvol (permuted_fiber (π w) (fiber w node φ))
  intro l
  refine (mapped_difference_rank _ _ _).trans ?_
  change ((streamLetters places polyL w.val l).map (eval (fun i => ((node i).val : K))) -
    waveShear (π w) ((expand l).map (base w node)).prod).rank ≤ k*loss
  rw [streamLetters_apply, ← permuted_product]
  refine le_trans ?_ (Nat.mul_le_mul_right loss (hl l))
  unfold polyL
  let y : V → K := fun i => ((node i).val : K)
  generalize expand l = word
  induction word with
  | nil =>
    have hone : (1 : Matrix X X (MvPolynomial V K)).map (eval y) = 1 := by
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply,h]
    simp only [List.map_nil,List.prod_nil,List.length_nil,zero_mul]
    change ((1 : Matrix X X (MvPolynomial V K)).map (eval y) - 1).rank ≤ 0
    simp [hone]
  | cons j word ih =>
    have hm (A B : Matrix X X (MvPolynomial V K)) :
        (A * B).map (eval y) = A.map (eval y) * B.map (eval y) := by
      ext a b
      simp [Matrix.mul_apply,map_sum]
    have split (A B C D : Matrix X X K) : A * B - C * D =
        (A-C) * B + C * (B-D) := by rw [sub_mul,mul_sub,sub_add_sub_cancel]
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.succ_mul]
    rw [show ∀ A B : Matrix X X (MvPolynomial V K), (A * B).map (eval (fun i => ((node i).val : K))) = A.map (eval y) * B.map (eval y) from hm,split,Nat.add_comm]
    exact (rankSumBound _ _).trans (Nat.add_le_add
      ((Matrix.rank_mul_le_left _ _).trans (hd w node j))
      ((Matrix.rank_mul_le_right _ _).trans ih))

#print axioms streamFiber
end Q484.SingleCrystal

