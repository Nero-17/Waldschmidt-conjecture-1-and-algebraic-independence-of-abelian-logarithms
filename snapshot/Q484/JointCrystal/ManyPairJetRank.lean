import Q484.JointCrystal.ManyPairJetRegisters
import Q484.JointCrystal.ManyPairJetCoordinate
import Q484.Main.SectionDimension
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Readout Q484.Stopping Q484.Smooth Module
open scoped Classical

theorem manyPairJetRank {S : Type} [Fintype S] [DecidableEq S]
    {r d n : ℕ} (h : Fin d ≃ Letter S) (F : Set (Words S r → ℤ)) (c : Words S r → ℚ)
    (hp : 0 < n) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)
    finrank ℚ V < finrank ℚ (equationSpace ℚ F) → n = finrank ℚ V →
    0 < n ∧ n ≤ Fintype.card (Words S r) ∧ n ≤ d^(2*r) := by
  intro V lt hn
  have hle : n ≤ Fintype.card (Words S r) := by
    rw [hn]
    simpa only [Module.finrank_pi] using V.finrank_le
  refine ⟨hp,hle,?_⟩
  have hd : Fintype.card (Letter S) = d := by simpa using Fintype.card_congr h.symm
  simpa only [Words,Fintype.card_fun,Fintype.card_fin,hd] using hle

theorem manyPairJetTransformNorm {S : Type} [Fintype S] [DecidableEq S]
    {r d m e : ℕ} (h : Fin d ≃ Letter S) (hd : d^(2*r) ≤ m)
    (B : Fin (2*r) → Matrix (Fin d) (Fin d) ℂ)
    (w : (Fin (2*r) → Fin d) → ℂ)
    (x : Words S r → ℂ)
    (he : ∀ g, globalFullTransform B w g = x (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g))
    (hB : ∀ t i j, ‖B t i j‖ ≤ (m:ℝ)^e)
    (hw : ∀ g, ‖w g‖ ≤ (m:ℝ)^e) :
    ‖x‖ ≤ (m:ℝ)^(1+e*(2*r)+e) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m:ℝ)^(1+e*(2*r)+e))).mpr
  intro i
  obtain ⟨g,rfl⟩ := (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h).surjective i
  rw [← he]
  unfold globalFullTransform
  refine (norm_sum_le _ _).trans ?_
  have hb (k : Fin (2*r) → Fin d) :
      ‖(∏ t, B t (k t) (g t)) * w k‖ ≤ ((m:ℝ)^e)^(2*r) * (m:ℝ)^e := by
    rw [norm_mul,norm_prod]
    apply mul_le_mul _ (hw k) (norm_nonneg _) (by positivity)
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (fun t _ => norm_nonneg (B t (k t) (g t)))
      (fun t _ => hB t (k t) (g t))
  refine (Finset.sum_le_sum (fun k _ => hb k)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    pow_add,pow_add,pow_one,pow_mul (m:ℝ) e (2*r),mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hd
#print axioms manyPairJetRank
#print axioms manyPairJetTransformNorm
end Q484.JointCrystal
