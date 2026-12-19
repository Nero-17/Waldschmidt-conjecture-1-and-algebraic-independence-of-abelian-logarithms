import Q484.JointCrystal.PairWindowBudgetN7

noncomputable section
namespace Q484.JointCrystal
open Q484.Smooth Q484.Stopping Q484.CompareFull
open scoped Classical

abbrev PairWindowAlphabetN7 (k₁ : ℕ) (β : Type) (d : ℕ) :=
  (Fin k₁ → β × Fin d) × RawDigit k₁

variable {k k₁ d m₀ J₀ : ℕ} {β G K : Type} [Fintype β] [DecidableEq β]
    [Field K] [Fintype G] [DecidableEq G]
    (e : Fin k ≃ Fin k₁ × β × Fin d)

def pairWindowLetterN7 (l : PairWindowAlphabetN7 k₁ β d) : RawDigit k :=
  Sum.elim (fun z => Sum.inl (activeShift (activeEmbedding e l.1) z))
    (fun mask => Sum.inr (mask.map (activeEmbedding e l.1))) l.2

def pairWindowSignN7 (l : PairWindowAlphabetN7 k₁ β d) : ℤ :=
  Sum.elim (fun _ => 1) (fun mask => (rawSign mask).val) l.2

theorem pairWindowRightN7 (m : ℕ) (l : PairWindowAlphabetN7 k₁ β d)
    (_ : boundedLetter m l.2) (mask : Finset (Fin k))
    (hf : pairWindowLetterN7 e l = Sum.inr mask) :
    pairWindowSignN7 l = 1 ∨ pairWindowSignN7 l = -1 := by
  rcases l with ⟨p,z | s⟩
  · cases hf
  · change (rawSign s).val = 1 ∨ (rawSign s).val = -1
    have hs := (rawSign s).property
    omega

variable (U : BoundedFrequency d m₀ →
  Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)

def pairWindowBlocksN7 (w : PairWindowAlphabetN7 k₁ β d × (Fin k₁ × β)) :
    Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K :=
  Sum.elim (fun z => jointFactors e w.1.1 (fun _ => U) z w.2) (fun _ => 1) w.1.2

theorem pairWindowAlignN7 (l : PairWindowAlphabetN7 k₁ β d)
    (hl : boundedLetter m₀ l.2) (f : Fin k → ℤ)
    (hf : pairWindowLetterN7 e l = Sum.inl f) :
    ∃ z : Fin k₁ → ℤ, (∀ i, (z i).natAbs ≤ m₀) ∧
      f = activeShift (activeEmbedding e l.1) z ∧
      ∀ a : Fin k₁ × β,
        pairWindowBlocksN7 e U (l,a) = jointFactors e l.1 (fun _ => U) z a ∧
        ∀ j, (activeFrequency (m := m₀) e l.1 z a).val j =
          f (e.symm (a.1,a.2,j)) := by
  rcases l with ⟨p,z | s⟩
  · change Sum.inl (α := Fin k → ℤ) (β := Finset (Fin k))
      (activeShift (activeEmbedding e p) z) = Sum.inl f at hf
    have hz : ∀ i, (z i).natAbs ≤ m₀ := hl
    have he := Sum.inl.inj hf
    subst f
    exact ⟨z,hz,rfl,fun a => ⟨rfl,activeFrequency_val e p z hz a⟩⟩
  · cases hf

theorem pairWindowLettersN7 (l : PairWindowAlphabetN7 k₁ β d)
    (hl : boundedLetter m₀ l.2) (f : Fin k → ℤ)
    (hf : pairWindowLetterN7 e l = Sum.inl f) :
    ∃ (pick : Fin k₁ → β × Fin d) (z : Fin k₁ → ℤ), (∀ i, (z i).natAbs ≤ m₀) ∧
      ∀ a, pairWindowBlocksN7 e U (l,a) = jointFactors e pick (fun _ => U) z a := by
  obtain ⟨z,hz,_,ha⟩ := pairWindowAlignN7 e U l hl f hf
  exact ⟨l.1,z,hz,fun a => (ha a).1⟩

#print axioms pairWindowLettersN7
end Q484.JointCrystal
