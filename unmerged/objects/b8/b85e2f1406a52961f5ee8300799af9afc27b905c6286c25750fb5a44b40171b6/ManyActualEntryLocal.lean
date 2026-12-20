import Q484.JointCrystal.ManyActualEntryGrid
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth NumberField MvPolynomial
open scoped NumberField Classical
noncomputable section
variable {F I J S E : Type} [Field F] [NumberField F] [Fintype S] [DecidableEq S]
    [Fintype I] [Fintype J] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k L : ℕ}

def manyWordCost (S : Type) [Fintype S] (k L : ℕ) : ℝ :=
  (Fintype.card (Words S k) : ℝ) * (1 + (L : ℝ)*L^(2*k))

def manyWordSum (a : Option (Letter S) → Fin L) (X : (F →ₐ[ℚ] ℂ) → Words S k → E)
    (φ : F →ₐ[ℚ] ℂ) : E := ∑ w, (manyWordWeight a w : ℂ) • X φ w

set_option maxHeartbeats 2000000 in
theorem manyWordLocal (T : Ideal (𝓞 F) → I → J → Words S k → F)
    (v G : Ideal (𝓞 F)) (a : Option (Letter S) → Fin L) (t : ℕ)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (coord : I → J → E →L[ℂ] ℂ) (X Y : (F →ₐ[ℚ] ℂ) → Words S k → E)
    (P ρ b g B ε : ℝ) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (hg : G ≠ ⊥) (hd : ∀ i j w, IdealClears G (T v i j w))
    (hn : (t : ℝ) * (Real.logb 2 (Ideal.absNorm G : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ P * ρ ^ (b - 1) / 3)
    (hc : ∀ φ i j w, φ (T v i j w) = coord i j (X φ w))
    (hx : ∀ φ w, ‖X φ w‖ ≤ B)
    (hy : ∀ φ, good φ → ∀ w, ‖X φ w - Y φ w‖ ≤ ε)
    (hδ : manyWordCost S k L * ε ≤ 1)
    (hbad : ((Finset.univ.filter (fun j => ¬ good j)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) * (manyWordCost S k L * B)^t)
       ≤ (2:ℝ) ^ (P * ρ ^ (b - 1)))
    (hgood : ((Finset.univ.filter good).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) *
       (t * (manyWordCost S k L * ε) * (manyWordCost S k L * B + 1)^t))
      ≤ (2:ℝ) ^ (-(P * ρ ^ g) + 2 * P * ρ ^ (b - 1))) :
    let M := (manyWordTerm T (manyWordPolynomial F k) v).map (MvPolynomial.eval fun u => gridNode F (a u))
    ∃ (G : Ideal (𝓞 F)) (Z : (F →ₐ[ℚ] ℂ) → E) (δ : ℝ),
      G ≠ ⊥ ∧ (∀ i j, IdealClears G (M i j)) ∧
      (t : ℝ) * (Real.logb 2 (Ideal.absNorm G : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ P * ρ ^ (b - 1) / 3 ∧
      (∀ (φ : F →ₐ[ℚ] ℂ) i j, φ (M i j) = coord i j (Z φ)) ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
      (∀ i ∈ Finset.univ.filter good, ‖Z i - manyWordSum a Y i‖ ≤ δ) ∧
      (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
        Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) * ‖Z i‖ ^ t) ≤ (2:ℝ) ^ (P * ρ ^ (b - 1)) ∧
      (∑ i ∈ Finset.univ.filter good, Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) *
        (t * δ * (‖Z i‖ + 1) ^ t)) ≤ (2:ℝ) ^ (-(P * ρ ^ g) + 2 * P * ρ ^ (b - 1)) := by
  intro M
  have hw : (∑ w : Words S k, ‖(manyWordWeight a w : ℂ)‖) ≤ manyWordCost S k L := by
    simpa only [manyWordCost,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun w _ => manyWordWeight_bound a (k:=k) w)
  have h0 : 0 ≤ manyWordCost S k L := le_trans (by positivity) hw
  have hz (φ : F →ₐ[ℚ] ℂ) : ‖manyWordSum a X φ‖ ≤ manyWordCost S k L * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hb)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hx φ w) (norm_nonneg _)
  refine ⟨G,manyWordSum a X,_,hg,manyWordGrid_den T v G a hd,hn,
    fun φ => manyWordGrid_coord T v a φ (X φ) coord (hc φ),mul_nonneg h0 he,hδ,?_,?_,?_⟩
  · intro φ hφ
    exact (manyWordGrid_error (X φ) (Y φ) a ε (hy φ (Finset.mem_filter.mp hφ).2)).trans
      (mul_le_mul_of_nonneg_right hw he)
  · refine le_trans ?_ hbad
    conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hz φ) _) (by positivity)
  · refine le_trans ?_ hgood
    conv_rhs => rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add_left (hz φ) _) _) (by positivity))
      (by positivity)

#print axioms manyWordLocal
end
end Q484.JointCrystal


