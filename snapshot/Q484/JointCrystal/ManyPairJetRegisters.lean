import Q484.SingleCrystal.StreamDirectionBox
import Q484.Criterion.JetRegisters
import Q484.General.SectionBudget
import Q484.JointCrystal.ManyArithmeticModels
namespace Q484.JointCrystal
open Q484.CompareFull Q484.CrystalFull Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open Q484.Smooth Q484.General Q484.Scales Q484.Stopping Q484.Upper Q484.Compression Module Filter
open scoped Classical NumberField
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem manyPairJetRegisters {S : Type} [Fintype S] [DecidableEq S]
    {r b : ℕ} (hb : 0 < b) (c : Words S r → ℚ) :
    ∀ᶠ t in atTop, ∀ j (F : Set (Words S r → ℤ)),
    (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^prevBits b t j) →
    ∀ {D m : ℕ} (p : MvPolynomial (Empty ⊕ Slots S) ℚ) (a : ManyNode S D) (U : Frame ℂ),
    equationSpace ℂ F ⊓ LinearMap.ker (rationalFunctional ℂ c) < equationSpace ℂ F →
    ∀ y : ManyNode S D → Words S r → ℂ, (∀ i, y i ∈ equationSpace ℂ F) →
    (∀ i, rationalFunctional ℂ c (y i) = 0) →
    (∀ i, ‖manyPhysicalJet r U (manyGridValue p) a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    let V := equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c)
    finrank ℚ V < finrank ℚ (equationSpace ℚ F) ∧
    ∃ n : ℕ, n = finrank ℚ V ∧
    ∃ (A : Matrix (Words S r) (Fin n) ℤ) (R : Matrix (Fin n) (Words S r) ℤ),
      (∀ i l, |A i l| ≤ (2:ℤ)^Q484.Scales.count b t j) ∧ R * A = 1 ∧
      Submodule.span ℤ (Set.range A.col) = rationalLattice V ∧
      ∀ i, ∃ u : Fin n → ℂ, (fun g => ∑ l, (A g l : ℂ) * u l) = y i ∧
      ∀ {K I J : Type} [Field K] [NumberField K] {d L : ℕ} (h : Fin d ≃ Letter S)
        (lift : S × Fin 5 ↪ MarkParam I J) (hL : L ≤ D+1) (x : MarkParam I J → Fin L),
        streamDirectionSmallNode lift hL x = i →
        ∀ (ψ : K →+* ℂ) (g : Fin (2*r) → Fin d),
        ‖globalFullTransform (fun _ : Fin (2*r) => manyBoxBasis h U (fun s => U * manyNodeMatrix ℂ i s))
          (fun w => ψ (eval (fun j => gridNode K (x j))
            ((streamDirectionGrid h lift r p a K).coeff w))) g -
          ∑ l, (A (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g) l : ℂ)*u l‖ ≤
            ((2:ℝ)^(m^4))⁻¹ := by
  filter_upwards [section_basis hb rfl (rationalFunctional ℚ c)] with t ht
  intro j F hF D m p a U lt y hy hz near V
  obtain ⟨n,B,hB,hs⟩ := ht j F hF
  obtain ⟨v,_,_,he⟩ := section_equations (rationalFunctional ℚ c)
  have hw : n = finrank ℚ V := by
    have hh := rational_equation_rank (insert v F)
    rw [(he F).1,(he F).2,Module.finrank_eq_card_basis B,Fintype.card_fin] at hh
    exact hh.symm
  obtain ⟨A,R,hA,hR,hspan⟩ := columnSplit V B
  refine ⟨rational_section_rank F c lt,n,hw,A,R,fun i l => ?_,hR,hspan,?_⟩
  · rw [hA]
    exact hB l i
  intro i
  have hm := section_to_basis F c (fun l => (B l).val) hs (y i) (hy i) (hz i)
  obtain ⟨u,hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have eq : (fun g => ∑ l, (A g l : ℂ)*u l) = y i := by
    rw [← hu]
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,hA]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨u,eq,?_⟩
  intro K I J _ _ d L h lift hL x hi ψ g
  subst i
  rw [streamDirectionBox h lift r p a hL x ψ U g,
    show (∑ l, (A (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g) l : ℂ)*u l) = _ from
      congrFun eq (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g)]
  exact (norm_le_pi_norm _ (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) h g)).trans (near _)

#print axioms manyPairJetRegisters
end Q484.JointCrystal
