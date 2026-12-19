import Q484.ReceivingFull.MixedEval
import Q484.ReceivingFull.MixedGauss
import Q484.ReceivingFull.MixedRename
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
noncomputable section

variable {n dim l : ℕ} {T : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))


variable {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (ψ : F →+* L) (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (x : F) (Y : Option (Fin dim) → E.ambientPoints F)


set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
theorem mixed_eval_close (Z : Option (Fin dim) → E.ambientPoints F)
    (v : Fin n ⊕ T → L) {δ H M : ℝ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H)
    (hy : mixedKeep C Y) (hz : mixedKeep C Z)
    (ht : ‖ψ x‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (hb : ∀ (r : Option (Fin dim)) (t : ρ) (m : Fin n → ℕ),
      ‖ψ (sectionJet C D (Y r) (hy r) (C.coord t) m)‖ * δ ^ (∑ u, m u) ≤ H)
    (hc : ∀ (r : Option (Fin dim)) (t : ρ) (m : Fin n → ℕ),
      ‖ψ (sectionJet C D (Z r) (hz r) (C.coord t) m)‖ * δ ^ (∑ u, m u) ≤ H)
    (hq : ∀ m, ‖ψ (q.coeff m)‖ ≤ M)
    (hs : ∀ ξ : Fin l → L, ‖ξ‖ ≤ δ/2 → ∀ r t, ∃ z : L,
      HasSum (fun k => ψ (sectionJet C D (Z r)
        (hz r) (C.coord t) k) * ∏ u, ξ (mixedBlock e h r u) ^ k u) z ∧
      HasSum (fun k => ψ (sectionJet C D (Y r)
        (hy r) (C.coord t) k) * ∏ u, (ξ + discOffset h (ψ x) (v ∘ e))
          (mixedBlock e h r u) ^ k u) z)
    (A J : ℕ) (j : Fin l → ℕ) (hj : (∑ u, j u) ≤ J) :
    let P := mixedDiscJet e h x A J (letterCoeff q (mixedCoordinates e h C D x Y)) j
    let a := letterCoeff q (mixedCoordinates e h C D x Z) j
    let B := M * H ^ q.totalDegree / δ ^ J
    ‖ψ a - eval v (MvPolynomial.map ψ P)‖ ≤ B * (1/2 : ℝ) ^ (A+1) ∧
    ‖eval v (MvPolynomial.map ψ P)‖ ≤ B := by
  intro P a B
  have ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max
  have hp := mixedLetterGauss e h C D x Y ψ hd.le hd1 hH ht (fun _ => hb) ultra q hq
  have ha := mixedLetterGauss e h C D x Z ψ hd.le hd1 hH ht (fun _ => hc) ultra q hq j
  have h₁ : ‖ψ a‖ ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 hj) (norm_nonneg _)).trans ha
  have h₂ : ‖eval v (MvPolynomial.map ψ P) - ψ a‖ ≤ B * (1/2 : ℝ) ^ (A+1) := by
    unfold P
    rw [mixedDiscJet_map_eval]
    refine discTransfer h _ (v ∘ e) _ (ψ ∘ letterCoeff q (mixedCoordinates e h C D x Z))
      j ultra A J hj hd hd1 ht (fun i => hv (e i)) hp (half_pos hd) ?_
    intro ξ hξ
    choose z hz' using hs ξ hξ
    let U := Sum.elim (fun _ : Unit => ψ x + ξ (h.symm (.inl ())))
      (fun r : Option (Fin dim) × ρ => z r.1 r.2)
    exact ⟨_,mixed_eval e h C D ψ q x Z hz ξ U rfl (fun r t => (hz' r t).1),
      mixed_eval e h C D ψ q x Y hy (ξ + discOffset h (ψ x) (v ∘ e)) U
        (by simp [U, discOffset]) (fun r t => (hz' r t).2)⟩
  refine ⟨by rw [norm_sub_rev]; exact h₂, ?_⟩
  have h₃ := h₂.trans (mul_le_of_le_one_right ((norm_nonneg _).trans h₁)
    (pow_le_one₀ (by norm_num) (by norm_num)))
  simpa only [sub_add_cancel] using (ultra (eval v (MvPolynomial.map ψ P) - ψ a) (ψ a)).trans
    (max_le h₃ h₁)

#print axioms mixed_eval_close
end
end Q484.ReceivingFull
