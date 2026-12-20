import Q484.CompareFull.JetDen
import Q484.General.MovingDirection
import Q484.JointCrystal.Receiving
import Q484.Division.IntegralNorm
namespace Q484.Katz
open Q484.Crystal Q484.Readout Q484.General Q484.Compression Q484.CompareFull Q484.Smooth
open scoped NumberField Classical
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem entry77RightNorm {k d N : ℕ} [NeZero N] {β G F I J K : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field F] [NumberField F] [NormedField K] [CharZero K] [IsUltrametricDist K]
    (φ : F →+* K) (χ : Fin k × β → G → G →* Fˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (L J₀ : ℕ)
    (idx : Fin d → Col I J) (ζ : F)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ)
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1) :
    let h := fun w : Fin k → Fin d => pureCoordinates k (Q484.JointCrystal.jetDirection I J F) (idx ∘ w)
    let right := jetRight χ q full L J₀ (movingDirection β h) ζ P m
    let D := Fintype.card (Fin k × β → G) * (L + full.card * (m-1)).factorial
    ∀ a i j, ‖φ (right a i j)‖ ≤ ‖(D:K)‖⁻¹ := by
  intro h right D
  have hz (w : Fin k → Fin d) : h w = 0 ∨ h w = 1 := by
    by_cases he : ∀ i, Q484.JointCrystal.jetDirection I J F (idx (w i)) = 1
    · right
      simp [h,pureCoordinates,he]
    push Not at he
    obtain ⟨i,hi⟩ := he
    left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change Q484.JointCrystal.jetDirection I J F (idx (w i)) = 0
    cases e : idx (w i) <;> simp [e,Q484.JointCrystal.jetDirection,Matrix.one_apply] at hi ⊢
    all_goals exact hi
  have hv (i j) : movingDirection β h i j = 0 ∨ movingDirection β h i j = 1 := by
    obtain ⟨x,rfl⟩ := (splitCornerEquiv (fullSelectionIndices (Fin k) (β × Fin d))).surjective i
    cases x <;> cases j <;>
      simp [movingDirection,expandMatrixRing,fullDirectionMatrixRing,Matrix.one_apply]
    all_goals first | exact or_iff_not_imp_left.mpr (fun h => not_not.mp h) | (split_ifs <;> first | exact Or.inl (fun _ => rfl) | (apply Or.imp (fun e _ => e) id; exact hz _) | (left; intro hh; contradiction))
  have int (i j) : ((1:ℕ):F)*movingDirection β h i j ∈ (integralClosure ℤ F).toSubring := by
    rcases hv i j with e|e <;> simp [e]
  have arch (ψ : F →+* ℂ) (i j) : ‖ψ (movingDirection β h i j)‖ ≤ 1 := by
    rcases hv i j with e|e <;> simp [e]
  intro a i j
  have clear : IdealClears (Ideal.span {(D:𝓞 F)}) (right a i j) := by
    simpa only [one_pow,mul_one,D] using
      (jetDen χ q full L J₀ (movingDirection β h) ζ P m hχ hroot int arch zero_le_one).1 a i j
  obtain ⟨b,eb⟩ := clear _ (Ideal.subset_span (Set.mem_singleton (D:𝓞 F)))
  have hd : 0 < D := by unfold D; positivity
  have hp : 0 < ‖(D:K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hd.ne')
  rw [← one_div,le_div_iff₀ hp,mul_comm,← norm_mul,← map_natCast φ D]
  rw [map_natCast] at eb
  rw [← map_mul,eb]
  exact Q484.Division.integral_norm_le_one φ b
#print axioms entry77RightNorm
end Q484.Katz



