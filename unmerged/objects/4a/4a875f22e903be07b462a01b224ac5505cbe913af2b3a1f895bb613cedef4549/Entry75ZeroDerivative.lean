import Mathlib
namespace Q484.JointCrystal

theorem entry75ZeroDerivative (S T : Set ℂ) (hs : S.Countable) (ht : T.Countable)
    (ho : IsOpen (S ∪ T)ᶜ) (f : ℂ → ℂ)
    (hd : ∀ z ∈ (S ∪ T)ᶜ, HasDerivAt f 0 z) :
    ∃ c, ∀ z ∈ (S ∪ T)ᶜ, f z = c :=
  ho.exists_is_const_of_deriv_eq_zero
    ((hs.union ht).isConnected_compl_of_one_lt_rank (by simp)).2
    (f := f) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (hd z hz).deriv)

theorem entry75QuasiPrimitive {G : Type*} [AddCommGroup G] (exp : ℂ →+ G)
    (count : Set.Countable {z | exp z = 0}) (closed : IsClosed {z | exp z = 0})
    (t a b : ℂ) (ht : t ≠ 0) (ζ : ℂ → ℂ) (r : G → ℂ)
    (hd : ∀ z, exp z ≠ 0 → exp (t*z) ≠ 0 →
      HasDerivAt (fun w => ζ (t*w) - (a*w + b*ζ w) - r (exp w)) 0 z) :
    ∃ error : G → ℂ, ∀ z, exp z ≠ 0 → exp (t*z) ≠ 0 →
      ζ (t*z) = a*z + b*ζ z + error (exp z) := by
  let S := {z | exp z = 0}
  let T := (fun z : ℂ => t*z) ⁻¹' S
  have tc : T.Countable := count.preimage
    (show Function.Injective (fun z : ℂ => t*z) from fun _ _ h => mul_left_cancel₀ ht h).injOn
  have topen : IsOpen (S ∪ T)ᶜ :=
    (closed.union (closed.preimage (continuous_const.mul continuous_id))).isOpen_compl
  obtain ⟨c,hc⟩ := entry75ZeroDerivative S T count tc topen
    (fun w => ζ (t*w) - (a*w + b*ζ w) - r (exp w))
    (fun z hz => hd z (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h)))
  refine ⟨fun P => c + r P,?_⟩
  intro z hz htz
  have mem : z ∈ (S ∪ T)ᶜ := fun h => h.elim hz htz
  have e := hc z mem
  linear_combination e

#print axioms entry75ZeroDerivative
#print axioms entry75QuasiPrimitive
end Q484.JointCrystal
