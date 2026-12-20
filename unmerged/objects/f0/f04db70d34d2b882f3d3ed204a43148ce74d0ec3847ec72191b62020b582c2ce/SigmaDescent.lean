import Q484.HeightFull.SigmaAlgebraic
import Q484.HeightFull.SigmaDouble
import Q484.HeightFull.SigmaChord
import Q484.HeightFull.SigmaExtension

namespace Q484.Height
open Q484.HeightGrid
noncomputable section

variable {B C : Type} [AddCommGroup B] [AddCommGroup C] {S A X Y ζ : ℂ → ℂ}
  {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
  (d : SlopeDisc S A X Y ζ ⊤) (ι : B →+ C) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (zeroes : ∀ z, S z = 0 ↔ u z = 0)
  (log : B → ℂ) (law : ∀ a, u (log a) = ι a)
  (L : Type) [Field L] [Algebra L ℂ]
  (coord : ∀ b t, u t = ι b → S t ≠ 0 → ∃ x y dy : L,
    algebraMap L ℂ x = X t ∧ algebraMap L ℂ y = Y t ∧ algebraMap L ℂ dy = deriv Y t)

include h d exactness zeroes law coord in
theorem sigma_multipliers (a b c : B) :
    ∃ x : L, algebraMap L ℂ x = sigmaMultiply S (log a) (log b) (log c) := by
  have diff (s t : ℂ) (hs : S s ≠ 0) (ht : S t ≠ 0) :
      S (s+t) * S (s-t) = (X t-X s)*(S s^2*S t^2) := by
    have e := d.diff s trivial t trivial
    rw [d.coord s trivial hs,d.coord t trivial ht] at e
    linear_combination e
  have pre (t : ℂ) (ht : t ∈ ({log a,log b,log c} : Set ℂ)) (st : S t ≠ 0) :
      ∃ x y dy : L, algebraMap L ℂ x = X t ∧ algebraMap L ℂ y = Y t ∧
        algebraMap L ℂ dy = deriv Y t := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl
    · exact coord a _ (law _) st
    · exact coord b _ (law _) st
    · exact coord c _ (law _) st
  apply h.all_algebraic u exactness zeroes (fun t => d.odd t trivial) L (log a) (log b) (log c)
  · intro t ht st
    obtain ⟨x,y,dy,hx,hy,hdy⟩ := pre t ht st
    exact h.sigma_double_algebraic diff (fun z => d.dx z trivial) L t st (d.dy t trivial st)
      ⟨y,hy⟩ (fun _ => ⟨dy,hdy⟩)
  · intro t ht r hr st sr
    obtain ⟨x,_,_,hx,_⟩ := pre t ht st
    obtain ⟨y,_,_,hy,_⟩ := pre r hr sr
    exact ⟨x-y,by rw [map_sub,hx,hy,diff r t sr st,mul_assoc]⟩
  · intro sz sv sw szv svw szw szvw
    apply sigmaMultiply_algebraic L d h.simple _ _ _ sz sv sw szv svw szw szvw
    intro t ht
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact coord a _ (law _) sz
    · exact coord b _ (law _) sv
    · exact coord c _ (law _) sw
    · exact coord (a+b) _ (by rw [map_add,law,law,map_add]) szv

def sigma_algebraic_extension : SigmaExtension B L :=
  SigmaExtension.of_periods L S h ι u exactness log law
    (sigma_multipliers h d ι u exactness zeroes log law L coord)

#print axioms sigma_multipliers
#print axioms sigma_algebraic_extension
end
end Q484.Height
