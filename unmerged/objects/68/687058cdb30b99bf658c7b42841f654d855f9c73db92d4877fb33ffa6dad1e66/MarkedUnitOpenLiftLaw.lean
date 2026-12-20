import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height.SigmaExtension

variable {B F T H : Type} [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)

def openLift (y : T) : D.Point q :=
  ⟨φ (p y), κ ⟨y - s (p y), by change p _ = 0; rw [map_sub,hs,sub_self]⟩⟩

theorem openLift_base (y : T) : (D.openLift q p κ s hs φ y).base = φ (p y) := rfl

theorem openLift_value (y : T) : (D.openLift q p κ s hs φ y).value =
    κ ⟨y - s (p y), by change p _ = 0; rw [map_sub,hs,sub_self]⟩ := rfl

theorem openLift_add (good : H → Prop)
    (hμ : ∀ a b, good a → good b → good (a+b) →
      s a + s b - s (a+b) = (κ.symm (D.μ (φ a) (φ b) q)).val)
    (x y : T) (hx : good (p x)) (hy : good (p y)) (hz : good (p x + p y)) :
    D.openLift q p κ s hs φ (x+y) =
      D.openLift q p κ s hs φ x + D.openLift q p κ s hs φ y := by
  apply Point.ext
  · exact (congrArg φ (map_add p x y)).trans (map_add φ _ _)
  · rw [add_value,openLift_value,openLift_value,openLift_value,openLift_base,openLift_base,
      ← κ.apply_symm_apply (D.μ _ _ _), ← map_add, ← map_add]
    apply congrArg κ
    apply Subtype.ext
    simp only [AddSubgroup.coe_add,map_add,← hμ _ _ hx hy hz]
    abel

#print axioms openLift_add
end Q484.Height.SigmaExtension
