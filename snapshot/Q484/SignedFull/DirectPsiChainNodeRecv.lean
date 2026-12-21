import Q484.SignedFull.DirectPsiChainNodeCost

namespace Q484.Signed.Direct
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Height Finset
open scoped NumberField Classical
variable {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]

theorem psiChainNodeRecv (v : ↥(receivingPlaces F place)) (a : F) {Cr : ℝ}
    (ha : v.val a ≤ Real.exp (receivingCost p Cr v.val)) :
    ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) a‖ ≤ Real.exp Cr := by
  let t := (receivingIndex F place).symm v
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  apply (receive_scale_le F p place t a (Real.exp Cr) (Real.exp_pos _).le).mp
  rw [← receivingIndex_val F place v] at ha
  refine ha.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply congrArg Real.exp
  unfold ballWeight receivingCost
  dsimp only [t]
  rw [div_right_comm (-Real.log _) (Module.finrank ℚ F : ℝ) (Real.log p),
    div_mul_cancel₀ _ hd, mul_comm]

theorem psiChainNodeRecvScale (v : ↥(receivingPlaces F place)) (z : F)
    {Cr C R : ℝ} {a N : ℕ} [NeZero N]
    (hC : Cr ≤ C) (hc : 0 ≤ C)
    (hbudget : C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ)) + Real.log N ≤ R^a)
    (hz : v.val z ≤ Real.exp (receivingCost p Cr v.val)) :
    ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) z‖ ≤ Real.exp (R^a) := by
  have hn := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast NeZero.pos N)
  apply (psiChainNodeRecv p place v z hz).trans
  apply Real.exp_le_exp.mpr
  refine hC.trans (le_trans ?_ hbudget)
  exact (le_mul_of_one_le_right hc ((le_add_of_nonneg_right hn).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _)))).trans (le_add_of_nonneg_right hn)
#print axioms psiChainNodeRecvScale
open Q484.JointCrystal Q484.Upper Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.Crystal Q484.AddChange
theorem psiChainNodeRecvBounds {I : Type} [Fintype I] [LinearOrder I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] {f : Col I (PairIndex I) ≃ Fin d}
    {Cr x Csample : ℝ} {q awayCount : ℕ}
    {coord : (Fin d → ZMod N) → Unit × P (Labels (upperMarks (I:=I))) → F}
    (h : ChainNodeCostBounds f p Cr q awayCount x Csample (receivingPlaces F place) coord) :
    ChainNodeBounds f q awayCount x Csample (receivingPlaces F place) coord ∧
    ∃ accept : ↥(receivingPlaces F place) → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card (CurveBoxBlock I → (Fin 2 → ZMod N))) ∧
      ∀ v y, accept v y → ∀ j,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm v)) (coord y j)‖ ≤
          Real.exp Cr := by
  refine ⟨ChainNodeCostBounds.forget f h,?_⟩
  obtain ⟨_,_,_,_,accept,_,_,b₀,_,heq,_,hcount,_,_,_,_,_,_,hrecv,_⟩ := h
  subst b₀
  exact ⟨accept,hcount,fun v y hy j => psiChainNodeRecv p place v _ (hrecv v y hy j)⟩
#print axioms psiChainNodeRecvBounds
end Q484.Signed.Direct
