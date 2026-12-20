import Q484.Crystal.DefectCovariance
import Q484.Crystal.DefectFormula
import Q484.JointCrystal.CMReferenceFrame

namespace Q484.JointCrystal
open Q484.Crystal
variable {K α ι G : Type} [Field K] [CharZero K] [DecidableEq α] [Group G] [MulAction G α]
    (σ : G → K ≃ₐ[ℚ] K) (M : α → ι → Matrix (Fin 2) (Fin 2) K)
local notation "F₀" => algebraicClosure ℚ K

def cmOrbitConclusion (G : Type) [Group G] [MulAction G α] : Prop :=
  (∀ t, Algebra.trdeg F₀ (periodField F₀ (endoEntries M) t) = ((3 * t.card : ℕ) : Cardinal)) ∨
  ∃! s : Finset α, s.Nonempty ∧ (∀ g : G, s.image (fun x => g • x) = s) ∧
    (∀ t, periodDefect (periodRank F₀ (endoEntries M)) t = 1 ↔ s ⊆ t) ∧
    ∀ t, Algebra.trdeg F₀ (periodField F₀ (endoEntries M) t) =
      ((3 * t.card - (if s ⊆ t then 1 else 0) : ℕ) : Cardinal)

theorem cmReferenceOrbit (bounds : periodBounds F₀ (endoEntries M))
    (cov : periodCovariant σ M) : cmOrbitConclusion M G := by
  rcases period_defect_classification _ _ bounds with full | ⟨s,⟨hs,least⟩,unique⟩
  · exact Or.inl full
  right
  have hn : s.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [periodDefect] at hs
  refine ⟨s, ⟨hn, period_least_stable _ _ (period_trdeg_invariant σ M cov) s least,
    least, period_defect_formula _ _ bounds s least⟩, ?_⟩
  rintro t ⟨_,_,ht,_⟩
  exact unique t ⟨(ht t).mpr (Finset.Subset.refl t),ht⟩

theorem cmFrameOrbit (frames : ∀ t, CMFrame F₀ M t)
    (gen : ∀ t, (frames t).generator) (cov : periodCovariant σ M) :
    cmOrbitConclusion M G :=
  cmReferenceOrbit σ M (cmFrameBounds frames gen) cov

#print axioms cmReferenceOrbit
#print axioms cmFrameOrbit
end Q484.JointCrystal
