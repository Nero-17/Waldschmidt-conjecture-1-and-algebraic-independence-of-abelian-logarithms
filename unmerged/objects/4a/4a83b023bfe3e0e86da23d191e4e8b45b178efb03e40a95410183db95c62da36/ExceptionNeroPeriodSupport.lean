import Q484.Crystal.ExceptionNeroPeriod
import Q484.MixedSlots.Stopping
import Q484.MixedSlots.SupportForms

namespace Q484.Crystal
open Q484.General Q484.Stopping Q484.MixedSlots MvPolynomial

variable {κ θ I : Type} [Fintype κ] [DecidableEq κ] {k p n D m : ℕ}
    {T : Matrix κ κ (MvPolynomial θ ℚ)} {h : (Fin k → κ) → ℂ}
    {S : Set (Fin k → κ)} {F : Set ((Fin k → κ) → ℤ)}

/-- Only columns occurring in supported words are constrained.  Their
multipliers need agree only after taking the product along the whole word. -/
theorem exceptionNeroPeriodSupport
    (stop : SlotStoppedAt k T h p n D m (supportForms S) F)
    (M : Matrix κ κ ℂ) (t : θ → ℂ) (a : κ → ℂ) (b : ℂ) (hb : b ≠ 0)
    (columns : ∀ w ∈ S, ∀ l : Fin k, ∀ r : κ,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r (w l) = a (w l) * M r (w l))
    (weights : ∀ w ∈ S, ∏ l, a (w l) = b) :
    ∀ v ∈ equationSpace ℂ F, (tensorMatrix k M).mulVec v ∈ equationSpace ℂ F := by
  intro v hv
  have supp := (mem_supportSpace_iff ℂ S v).mp (stop.2.2.2.2.1 ℂ hv)
  have eq : (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec v =
      b • (tensorMatrix k M).mulVec v := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ S
    · simp only [tensorMatrix, Matrix.of_apply, columns w hw, Finset.prod_mul_distrib,
        weights w hw, mul_assoc]
    · rw [supp w hw, mul_zero, mul_zero, mul_zero]
  have stable := stop.2.2.2.2.2.1 v hv t
  rw [eq] at stable
  have back := (equationSpace ℂ F).smul_mem b⁻¹ stable
  rwa [inv_smul_smul₀ hb] at back

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Each direct summand uses the shear of its own endpoint.  Across labels
the ordered words may be permuted without changing endpoint multiplicities. -/
theorem exceptionNeroPeriodOrdered
    (stop : SlotStoppedAt k T h p n D m (supportForms S) F)
    (tag : κ → I) (order : Fin k → I)
    (ordered : ∀ w ∈ S, ∃ σ : Equiv.Perm (Fin k), ∀ l, tag (w l) = order (σ l))
    (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0)
    (entry : κ → κ → M₂ →ₗ[ℂ] ℂ)
    (realize : ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∀ w ∈ S, ∀ l : Fin k, ∀ r : κ,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r (w l) =
        entry r (w l) (fiveShears (fun j => z (tag (w l),j)))) :
    ∀ v ∈ equationSpace ℂ F,
      (tensorMatrix k (Matrix.of fun r s => entry r s (U (tag s))⁻¹)).mulVec v ∈
        equationSpace ℂ F := by
  obtain ⟨c,z,hc⟩ := exceptionNeroPeriod U hu
  obtain ⟨t,ht⟩ := realize z
  refine exceptionNeroPeriodSupport stop _ t (fun j => c (tag j)) (∏ l, c (order l))
    (Finset.prod_ne_zero_iff.mpr (fun l _ => (hc (order l)).1)) ?_ ?_
  · intro w hw l r
    rw [ht w hw l r, (hc (tag (w l))).2.2.1, map_smul, smul_eq_mul, Matrix.of_apply]
  · intro w hw
    obtain ⟨σ,hσ⟩ := ordered w hw
    simp only [hσ]
    exact Equiv.prod_comp σ (fun l => c (order l))

#print axioms exceptionNeroPeriodSupport
#print axioms exceptionNeroPeriodOrdered
end Q484.Crystal
