import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height.SigmaExtension
variable {B F T H : Type} [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H]
    [Infinite H] (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)
    (bad : Set H) (finite : bad.Finite) (ψ : T →+ D.Point q)
    (good : ∀ y, p y ∉ bad → ψ y = ⟨φ (p y),κ ⟨y-s (p y), by
      change p _ = 0; rw [map_sub,hs,sub_self]⟩⟩)

include good finite in
theorem openLiftFull :
    (∀ y, (ψ y).base = φ (p y)) ∧
    (∀ x : p.ker, ψ x.val = ⟨0,κ x⟩) ∧
    (∀ a ∉ bad, ψ (s a) = D.zeroSection q (φ a)) := by
  have pr (y : T) (hy : p y ∉ bad) : (ψ y).base = φ (p y) := by rw [good y hy]
  have proj (y : T) : (ψ y).base = φ (p y) := by
    have hf := finite.union (finite.preimage (add_right_injective (p y)).injOn)
    obtain ⟨a,ha⟩ := hf.exists_notMem
    have ey := pr (y+s a) (by rw [map_add,hs]; exact fun h => ha (Or.inr h))
    rw [map_add,add_base,pr (s a) (by rw [hs]; exact fun h => ha (Or.inl h)),
      map_add p,map_add φ] at ey
    exact add_right_cancel ey
  have sec (a : H) (ha : a ∉ bad) : ψ (s a) = D.zeroSection q (φ a) := by
    rw [good _ (by rw [hs]; exact ha)]
    apply Point.ext
    · exact congrArg φ (hs a)
    · change κ _ = 0
      rw [← map_zero κ]
      apply congrArg κ
      apply Subtype.ext
      change s a - s (p (s a)) = 0
      rw [hs,sub_self]
  refine ⟨proj,?_,sec⟩
  intro x
  obtain ⟨a,ha⟩ := finite.exists_notMem
  have h : p (x.val+s a) = a := by rw [map_add,show p x.val = 0 from x.property,hs,zero_add]
  have e := good (x.val+s a) (by rw [h]; exact ha)
  rw [map_add,sec a ha] at e
  apply Point.ext
  · rw [proj,show p x.val = 0 from x.property,map_zero]
  · have ev := congrArg Point.value e
    rw [add_value,proj,show p x.val = 0 from x.property,map_zero,D.zero,add_zero] at ev
    change (ψ x.val).value + 0 = κ _ at ev
    rw [add_zero] at ev
    refine ev.trans (congrArg κ ?_)
    apply Subtype.ext
    change x.val + s a - s (p (x.val+s a)) = x.val
    rw [h,add_sub_cancel_right]

#print axioms openLiftFull
end Q484.Height.SigmaExtension
