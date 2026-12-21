import Q484.Katz.Entry77FullDen
import Q484.Katz.Entry77RowCut
import Q484.HeightFull.ChosenIdealWord
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.Criterion Q484.HeightGrid Q484.Smooth NumberField MvPolynomial
set_option maxHeartbeats 1600000

theorem entry77ExpandDen {F V W T : Type} [Field F] [NumberField F]
    (s : Finset T) (c : T → F) (words : T → List W) (P : W → MvPolynomial V F)
    (D E : Ideal (𝓞 F)) (r : ℕ) (hc : ∀ t ∈ s, IdealClears D (c t))
    (hp : ∀ w, gridIdealClear E (P w)) (hl : ∀ t ∈ s, (words t).length ≤ r) :
    gridIdealClear (D * E^r) (entry77Expand s (C ∘ c) words P) := by
  have word (l : List W) : gridIdealClear (E ^ l.length) (l.map P).prod := by
    induction l with
    | nil => exact gridIdealClear.one _
    | cons w l ih =>
      rw [List.length_cons,pow_succ',List.map_cons,List.prod_cons]
      exact (hp w).mul ih
  unfold entry77Expand
  exact gridIdealClear.sum _ _ _ fun t ht =>
    (gridIdealClear.of_scalar (hc t ht)).mul ((word (words t)).raise (hl t ht))

theorem entry77FullExpandDen {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (q : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ) {n : ℕ} (y : Node I J n) :
    ∃ d : ℕ, 0 < d ∧ ∀ (F : Type) [Field F] [NumberField F] {T : Type}
      (s : Finset T) (c : T → F) (words : T → List (Fin (2 * degreeBound q) → Col I J))
      (D : Ideal (𝓞 F)) (r : ℕ), (∀ t ∈ s, IdealClears D (c t)) →
      (∀ t ∈ s, (words t).length ≤ r) →
      gridIdealClear (D * (Ideal.span {(d : 𝓞 F)})^r)
        (entry77Expand s (C ∘ c) words (fun w => MvPolynomial.map (algebraMap ℚ F)
          (entry77FullPoly entry77Idx q (fiveShears (fun i => ((y (.inr i)).val : ℚ))) w))) := by
  obtain ⟨d,hd,hp⟩ := entry77FullDen q y
  refine ⟨d,hd,?_⟩
  intro F _ _ T s c words D r hc hl
  exact entry77ExpandDen s c words _ D _ r hc (hp F) hl

#print axioms entry77FullExpandDen
end Q484.Katz
