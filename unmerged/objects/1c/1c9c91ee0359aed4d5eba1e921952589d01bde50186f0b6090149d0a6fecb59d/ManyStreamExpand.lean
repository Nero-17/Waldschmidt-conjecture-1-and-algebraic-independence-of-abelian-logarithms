import Q484.CompareFull.ExpandAlphabet

namespace Q484.CompareFull
open Q484.Smooth Q484.Stopping Matrix
open scoped Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
variable {k d m slots J : ℕ} {β I G K : Type} [Field K]
  [Fintype β] [DecidableEq β] [Fintype G] [DecidableEq G]
  (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
local notation "R" => (Fin k × β)
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))

variable (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
  (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
  (right : UnitSign → Matrix
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J)))
    (Y × ((T × (Fin k × β → G)) × (Fin k × β → JetIndex d J))) K)
theorem manyStreamAlphabet (hk : 0 < k) (t₀ : I) (w : I × RawDigit k) :
    (rawExpansion (m := m) idx pick t₀ w).length ≤ k ∧
    rawLetters T Y idx pick left right w =
      ((rawExpansion (m := m) idx pick t₀ w).map (singleLetters T Y left right)).prod := by
  obtain ⟨t,l⟩ := w
  cases l with
  | inr s =>
    simp only [rawExpansion, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    exact ⟨hk,rfl⟩
  | inl z =>
    constructor
    · simp [rawExpansion]
    · let p := pick t
      let U := jointFactors idx p left z
      have hs : ∀ r : R, r.2 ≠ (p r.1).1 → U r = 1 := by
        intro r hr
        simp [U,jointFactors,hr]
      refine (expandShift T Y (fun a => (p a).1) U hs).trans ?_
      simp only [rawExpansion,List.map_map,List.map_ofFn,Function.comp_def]
      have he : (fun a : Fin k => fieldOriginalShift T Y (a,(p a).1) (U (a,(p a).1))) =
          (fun a : Fin k => singleLetters T Y left right (.inl ((a,(pick t a).1),activeFrequency idx (pick t) z (a,(pick t a).1)))) := by
        funext a
        simp [singleLetters,U,jointFactors,p]
      rw [he]
      congr 1 <;> congr 1 <;> exact Subsingleton.elim _ _
end
#print axioms manyStreamAlphabet
end
end Q484.CompareFull


