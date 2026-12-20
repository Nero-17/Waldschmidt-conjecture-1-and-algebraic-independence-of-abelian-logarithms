import Q484.HeightFull.SigmaPairAction
import Q484.HeightFull.SigmaChordGalois
namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid
variable {B C K L : Type} [AddCommGroup B] [AddCommGroup C]
  [Field K] [Field L] [Algebra K L] [Algebra L ℂ] (g : L ≃ₐ[K] L)
  {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
  (d : SlopeDisc S A X Y ζ ⊤) (ι : B →+ C) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (zeroes : ∀ z, S z = 0 ↔ u z = 0)
  (log : B → ℂ) (law : ∀ a, u (log a) = ι a)
  (inj : Function.Injective ι) (f : B →+ B) (mono : Function.Injective f)
  (coords : ∀ b z t, u z = ι b → u t = ι (f b) → b ≠ 0 →
    GalMatch g (X z) (X t) ∧ GalMatch g (Y z) (Y t) ∧ GalMatch g (deriv Y z) (deriv Y t))

include h d exactness zeroes law inj mono coords in
theorem mult_match (a b c : B) :
    GalMatch g (sigmaMultiply S (log a) (log b) (log c))
      (sigmaMultiply S (log (f a)) (log (f b)) (log (f c))) := by
  have zero (r t : B) : sigmaMultiply S (log 0) (log r) (log t) = 1 := by
    have e : u (log 0) = u 0 := by rw [law,map_zero,map_zero]
    rw [h.mult_replace u exactness e rfl rfl,h.zero_first]
  by_cases ha : a = 0
  · subst a
    rw [map_zero,zero,zero]
    exact GalMatch.one g
  by_cases hb : b = 0
  · subst b
    rw [map_zero,h.swap (log a),h.swap (log (f a)),zero,zero]
    exact GalMatch.one g
  by_cases hc : c = 0
  · subst c
    rw [map_zero,← h.cycle (log 0) (log a),← h.cycle (log 0) (log (f a)),zero,zero]
    exact GalMatch.one g
  have co := fun r => coords r _ _ (law r) (law (f r))
  have opp := h.opposite_match g d ι u exactness zeroes log law inj f mono co
  by_cases hab : a+b = 0
  · exact opp a b c ha hb hc hab
  by_cases hbc : b+c = 0
  · rw [h.cycle (log a),h.cycle (log (f a))]
    exact opp b c a hb hc ha hbc
  by_cases hac : a+c = 0
  · rw [h.swap (log a),h.cycle (log b),h.swap (log (f a)),h.cycle (log (f b))]
    exact opp a c b ha hc hb hac
  have nz (r : B) (z : ℂ) (e : u z = ι r) (ne : r ≠ 0) : S z ≠ 0 :=
    mt (zeroes _).mp (by rw [e]; exact (map_ne_zero_iff ι inj).mpr ne)
  have add (r s : B) : u (log r + log s) = ι (r+s) := by rw [map_add,law,law,map_add]
  have sum (r s t : B) : u (log r + log s + log t) = ι (r+s+t) := by
    rw [map_add,add,law,map_add ι (r+s)]
  have total (r s t : B) (nr : r ≠ 0) (ns : s ≠ 0) (nrs : r+s ≠ 0)
      (e : r+s+t = 0) : sigmaMultiply S (log r) (log s) (log t) = -1 := by
    have et : u (log t) = u (-(log r+log s)) := by
      rw [law,map_neg,add,← map_neg,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)]
    rw [h.mult_replace u exactness rfl rfl et]
    exact h.zero_total _ _ (fun z => d.odd z trivial) (nz _ _ (law _) nr)
      (nz _ _ (law _) ns) (nz _ _ (add r s) nrs)
  have nf {r : B} (e : r ≠ 0) := (map_ne_zero_iff f mono).mpr e
  have nab : f a + f b ≠ 0 := by rw [← map_add]; exact nf hab
  by_cases hall : a+b+c = 0
  · rw [total a b c ha hb hab hall,total (f a) (f b) (f c) (nf ha) (nf hb) nab
      (by rw [← map_add,← map_add,hall,map_zero])]
    exact (GalMatch.one g).neg
  exact sigmaMultiply_galois g d h.simple _ _ _ _ _ _
    (nz _ _ (law _) ha) (nz _ _ (law _) hb) (nz _ _ (law _) hc)
    (nz _ _ (add a b) hab) (nz _ _ (add b c) hbc) (nz _ _ (add a c) hac)
    (nz _ _ (sum a b c) hall)
    (nz _ _ (law _) (nf ha)) (nz _ _ (law _) (nf hb)) (nz _ _ (law _) (nf hc))
    (nz _ _ (add _ _) nab) (nz _ _ (add (f b) (f c)) (by rw [← map_add]; exact nf hbc))
    (nz _ _ (add (f a) (f c)) (by rw [← map_add]; exact nf hac))
    (nz _ _ (sum (f a) (f b) (f c)) (by rw [← map_add,← map_add]; exact nf hall))
    (co a ha) (co b hb) (co c hc)
    (coords (a+b) _ _ (add a b) (by rw [map_add f]; exact add _ _) hab)

#print axioms mult_match
end Q484.Height.SigmaPeriods
