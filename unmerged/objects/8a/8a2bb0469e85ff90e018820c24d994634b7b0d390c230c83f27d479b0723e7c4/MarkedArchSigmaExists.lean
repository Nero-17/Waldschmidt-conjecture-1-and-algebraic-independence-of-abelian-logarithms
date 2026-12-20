import Q484.HeightFull.MarkedArchSigma
namespace Q484.HeightFull
open Q484.Height
variable {F B : Type} [Field F] [AddCommGroup B]
  {σ : F →+* ℂ} {g₂ : F} {x y : B → F} {S : ℂ → ℂ} {log : B → ℂ}

theorem markedArchSigmaRational (d : MarkedArchSigmaData σ g₂ x y S log)
    (a b c : B) : ∃ t : F, σ t = sigmaMultiply S (log a) (log b) (log c) := by
  by_cases ha : a = 0
  · subst a
    exact ⟨1,by rw [d.zeroValue,map_one]⟩
  by_cases hb : b = 0
  · subst b
    exact ⟨1,by rw [d.periods.swap,d.zeroValue,map_one]⟩
  by_cases hc : c = 0
  · subst c
    exact ⟨1,by rw [← d.periods.cycle,d.zeroValue,map_one]⟩
  have opp (u v w : B) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (h : u+v = 0) :
      ∃ t : F, σ t = sigmaMultiply S (log u) (log v) (log w) := by
    by_cases e : w = u
    · subst w
      exact ⟨_,(d.repeatedValue u v hu h).symm⟩
    by_cases p : w = v
    · subst w
      rw [d.periods.swap]
      exact ⟨_,(d.repeatedValue v u hv ((add_comm v u).trans h)).symm⟩
    exact ⟨_,(d.oppositeValue u v w hu hw h e p).symm⟩
  by_cases hab : a+b = 0
  · exact opp a b c ha hb hc hab
  by_cases hbc : b+c = 0
  · rw [d.periods.cycle]
    exact opp b c a hb hc ha hbc
  by_cases hac : a+c = 0
  · rw [d.periods.swap,d.periods.cycle]
    exact opp a c b ha hc hb hac
  by_cases ht : a+b+c = 0
  · exact ⟨-1,by rw [d.totalValue a b c ha hb hab ht,map_neg,map_one]⟩
  exact ⟨_,(d.genericValue a b c ha hb hc hab hbc hac ht).symm⟩

theorem markedArchSigmaExists [Algebra F ℂ]
    (d : MarkedArchSigmaData (algebraMap F ℂ) g₂ x y S log) :
    ∃ D : SigmaExtension B F, ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c) := by
  letI := d.group
  exact ⟨SigmaExtension.of_periods F S d.periods d.emb d.proj d.exactness log d.law
    (markedArchSigmaRational d), SigmaExtension.of_periods_value F S d.periods d.emb
    d.proj d.exactness log d.law (markedArchSigmaRational d)⟩

#print axioms markedArchSigmaExists
end Q484.HeightFull

