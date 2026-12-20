import Q484.HeightFull.MovingPolyDen
import Q484.HeightGrid.NodesFixed
import Q484.SignedFull.SingleChartBound
import Q484.CompareFull.JetDen
import Q484.HeightGrid.NodesCost

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)

local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

theorem chosenModelDen {n c : ℕ} (hl : ∀ r u i j, clearsGrid n (left r u i j))
    (hw : ∀ j, clearsGrid c (w j)) (hroot : ζ ^ N = 1)
    (hd : Fintype.card (Fin k × β → G) * c ^ (J + full.card * (m-1)) *
      (J + full.card * (m-1)).factorial ∣ n)
    (l : SingleAlphabet (Fin k × β) d m) (a b : Rows) :
    clearsGrid n (modelReplacement P full m J J₀ left w χ ζ q l a b) := by
  cases l with
  | inl p =>
    simp only [modelReplacement,Sum.elim_inl,Matrix.of_apply]
    split_ifs
    · exact hl _ _ _ _
    all_goals exact ⟨0,by simp⟩
  | inr t =>
    have hv (i : ↥(allSelections (Fin k) (β × Fin d)))
        (j : ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) :
        clearsGrid c (movingDirection β w i j) := by
      obtain ⟨x,rfl⟩ := (splitCornerEquiv (fullSelectionIndices (Fin k) (β × Fin d))).surjective i
      have h₀ : clearsGrid c (0 : MvPolynomial Vars K) := ⟨0,by simp⟩
      have h₁ : clearsGrid c (1 : MvPolynomial Vars K) := ⟨C (c : 𝓞 K),by simp⟩
      cases x <;> cases j <;>
        simp [movingDirection,expandMatrixRing,fullDirectionMatrixRing,Matrix.one_apply] <;>
        (try split) <;> first | exact h₀ | exact h₁ | exact hw _
    simp only [modelReplacement,Sum.elim_inr,movingBlocks,Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply,Prod.fst_swap,Prod.snd_swap]
    split
    · apply clearsGrid.dvd _ hd
      unfold movingGlobalJet
      refine movingPolyDen _ _ _ _ _ _ _ _ ?_ _ ?_ _ _
      · intro x g
        refine ⟨N,NeZero.ne N,?_⟩
        have hz : (ζ ^ t.val) ^ N = 1 := by
          rw [← zpow_natCast,← zpow_mul,mul_comm t.val,zpow_mul,zpow_natCast,hroot,one_zpow]
        rw [← pow_mul,mul_comm _ N,pow_mul,hz,one_pow]
      · intro i j
        have ht : clearsGrid 1 (C (t.val : K) : MvPolynomial Vars K) :=
          ⟨C (t.val : 𝓞 K),by simp⟩
        simpa only [one_mul] using ht.mul (hv i j)
    · exact ⟨0,by simp⟩

open Q484.Crystal in
theorem chosenMarkedDen {I J' : Type} [Fintype I] [DecidableEq I]
    [Fintype J'] [DecidableEq J'] [Fintype (Col I J')] [DecidableEq (Col I J')]
    (row col : J' → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J') ℚ) (a : MarkIndex I J' → ℤ)
    (e : Fin d ≃ Col I J') (j : Fin (2*r) → Fin d) :
    clearsGrid (gridDenominator row col r f a) (coefficients row col r f a K (e ∘ j)) :=
  (fixed_grid_denominator row col r f a).choose_spec.2 K (e ∘ j)

#print axioms chosenMarkedDen
#print axioms chosenModelDen
end Q484.CompareFull

