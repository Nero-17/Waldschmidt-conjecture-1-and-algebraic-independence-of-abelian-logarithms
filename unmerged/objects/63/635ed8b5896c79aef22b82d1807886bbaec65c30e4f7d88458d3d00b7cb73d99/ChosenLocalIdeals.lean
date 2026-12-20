import Q484.HeightFull.ChosenValIdeal
import Q484.HeightFull.ChosenPsiOrder

namespace Q484.HeightGrid
open NumberField IsDedekindDomain Q484.Local Q484.Smooth
open scoped Classical NumberField
variable {F I : Type} [Field F] [NumberField F]

theorem chosenLocalIdeals (family : I → F → Prop) (good : FinitePlace F → I → Prop)
    (H G : ℝ) (f : FinitePlace F → ℝ)
    (hf : ∀ v, 0 ≤ f v) (hc : ∀ t, coefficientCost t f (fun _ => 0) ≤ G)
    (hall : ∀ y, jointEnvelope (family y) H)
    (hg : ∀ (v : FinitePlace F) y, good v y → ∀ z, family y z → v z ≤ Real.exp (f v)) :
    ∃ (D : I → Ideal (𝓞 F)) (L : Ideal (𝓞 F)),
      (∀ y, D y ≠ ⊥) ∧ L ≠ ⊥ ∧ (∀ y, normalizedLogNorm (D y) ≤ H) ∧
      normalizedLogNorm L ≤ G ∧ (∀ y z, family y z → IdealClears (D y) z) ∧
      ∀ v y, good v y → emultiplicity v.maximalIdeal.asIdeal (D y) ≤
        emultiplicity v.maximalIdeal.asIdeal L := by
  obtain ⟨L,hL,hnL,hl,_⟩ := chosenValIdeal f (fun _ => 0) hf (fun _ => le_rfl) hc
  have single (y : I) : ∃ D : Ideal (𝓞 F), D ≠ ⊥ ∧ normalizedLogNorm D ≤ H ∧
      (∀ z, family y z → IdealClears D z) ∧
      ∀ v, good v y → emultiplicity v.maximalIdeal.asIdeal D ≤
        emultiplicity v.maximalIdeal.asIdeal L := by
    obtain ⟨g,a,hg₀,ha,hfin,_,hcost⟩ := hall y
    let b := fun v => if good v y then min (g v) (f v) else g v
    have hb (v) : 0 ≤ b v := by
      unfold b
      split
      · exact le_min (hg₀ v) (hf v)
      · exact hg₀ v
    have hbc (t) : coefficientCost t b a ≤ H := by
      refine le_trans ?_ (hcost t)
      unfold coefficientCost
      refine add_le_add (Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right ?_
        (Nat.cast_nonneg _)) le_rfl
      unfold b
      split
      · exact min_le_left _ _
      · exact le_rfl
    obtain ⟨D,hD,hnD,hd,hclear⟩ := chosenValIdeal b a hb ha hbc
    refine ⟨D,hD,hnD,?_,?_⟩
    · intro z hz
      apply hclear z
      intro v
      unfold b
      split
      · rename_i h
        rw [Real.exp_monotone.map_min]
        exact le_min (hfin v _ hz) (hg v y h _ hz)
      · exact hfin v _ hz
    · intro v hv
      rw [hd,hl]
      have he : FinitePlace.mk v.maximalIdeal = v :=
        (FinitePlace.equivHeightOneSpectrum (K := F)).symm_apply_apply v
      rw [he]
      apply Nat.cast_le.mpr
      apply Nat.floor_mono
      apply div_le_div_of_nonneg_right
      · simp [b,hv]
      · exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
  choose D hD hnD clear ord using single
  exact ⟨D,L,hD,hL,hnD,hnL,clear,fun v y => ord y v⟩

#print axioms chosenLocalIdeals
end Q484.HeightGrid
