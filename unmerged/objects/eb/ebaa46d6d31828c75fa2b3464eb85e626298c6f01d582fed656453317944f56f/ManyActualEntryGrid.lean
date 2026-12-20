import Q484.JointCrystal.ManyActualEntryResidues
import Q484.Smooth.StationDen
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Smooth NumberField MvPolynomial
open scoped NumberField Classical
noncomputable section
variable {F I J S : Type} [Field F] [NumberField F] [Fintype S] [DecidableEq S] {k L : ℕ}

def manyWordWeight (a : Option (Letter S) → Fin L) (w : Words S k) : ℤ :=
  (∏ i, if (w i).2.1 = (w i).2.2 then 1 else 0) -
    (a none).val * ∏ i, ((a (some (w i))).val : ℤ)

theorem manyWordGrid (T : Ideal (𝓞 F) → I → J → Words S k → F)
    (v : Ideal (𝓞 F)) (a : Option (Letter S) → Fin L) (i : I) (j : J) :
    ((manyWordTerm T (manyWordPolynomial F k) v).map (eval fun u => gridNode F (a u))) i j =
      ∑ w, T v i j w * (manyWordWeight a w : F) := by
  simp [manyWordTerm,manyWordPolynomial,manyWordWeight,gridNode,pureCoordinates,
    manyDirection,Matrix.one_apply,apply_ite]

theorem manyWordGrid_den (T : Ideal (𝓞 F) → I → J → Words S k → F)
    (v G : Ideal (𝓞 F)) (a : Option (Letter S) → Fin L)
    (h : ∀ i j w, IdealClears G (T v i j w)) (i : I) (j : J) :
    IdealClears G (((manyWordTerm T (manyWordPolynomial F k) v).map
      (eval fun u => gridNode F (a u))) i j) := by
  rw [manyWordGrid]
  refine IdealClears.sum ?_
  intro w _ r hr
  obtain ⟨b,hb⟩ := h i j w r hr
  exact ⟨b * (manyWordWeight a w : 𝓞 F), by rw [← mul_assoc,hb,map_mul,map_intCast]⟩

theorem manyWordGrid_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : Words S k → E) (a : Option (Letter S) → Fin L) (ε : ℝ)
    (h : ∀ w, ‖X w - Y w‖ ≤ ε) :
    ‖(∑ w, (manyWordWeight a w : ℂ) • X w) -
      (∑ w, (manyWordWeight a w : ℂ) • Y w)‖ ≤
      (∑ w : Words S k, ‖(manyWordWeight a w : ℂ)‖) * ε := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left (h w) (norm_nonneg _)
theorem manyWordGrid_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Ideal (𝓞 F) → I → J → Words S k → F) (v : Ideal (𝓞 F))
    (a : Option (Letter S) → Fin L) (φ : F →ₐ[ℚ] ℂ) (X : Words S k → E)
    (coord : I → J → E →L[ℂ] ℂ)
    (h : ∀ i j w, φ (T v i j w) = coord i j (X w)) (i : I) (j : J) :
    φ (((manyWordTerm T (manyWordPolynomial F k) v).map
      (eval fun u => gridNode F (a u))) i j) =
      coord i j (∑ w, (manyWordWeight a w : ℂ) • X w) := by
  rw [manyWordGrid]
  simp only [map_sum,map_mul,map_intCast,h,map_smul,smul_eq_mul,mul_comm]

theorem manyWordWeight_bound (a : Option (Letter S) → Fin L) (w : Words S k) :
    ‖(manyWordWeight a w : ℂ)‖ ≤ 1 + (L : ℝ)*L^(2*k) := by
  unfold manyWordWeight
  rw [Int.cast_sub, Int.cast_mul,Int.cast_prod,Int.cast_prod]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_prod]
    refine le_trans (Finset.prod_le_prod₀ (g:=fun _ => (1:ℝ)) (fun _ _ => norm_nonneg _) ?_) (by simp)
    intro i _
    split <;> simp
  · rw [norm_mul,norm_prod]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · simp only [Int.cast_natCast,Complex.norm_natCast]
      exact_mod_cast (a none).isLt.le
    · have hb := Finset.prod_le_prod₀ (s:=Finset.univ)
        (f:=fun i => ‖(((a (some (w i))).val : ℤ) : ℂ)‖)
        (g:=fun _ => (L:ℝ)) (fun _ _ => norm_nonneg _) (by
          intro i _
          simp only [Int.cast_natCast,Complex.norm_natCast]
          exact_mod_cast (a (some (w i))).isLt.le)
      simpa using hb

#print axioms manyWordGrid_den
#print axioms manyWordGrid_coord
#print axioms manyWordGrid_error
#print axioms manyWordWeight_bound
end
end Q484.JointCrystal



