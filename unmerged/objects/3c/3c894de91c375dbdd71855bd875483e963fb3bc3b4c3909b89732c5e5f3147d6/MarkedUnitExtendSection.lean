import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height.SigmaExtension
variable {B F T H : Type} [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (φ : H →+ B) (ψ : T →+ D.Point q)
    (proj : ∀ y, (ψ y).base = φ (p y))
    (kernel : ∀ x : p.ker, ψ x.val = ⟨0,κ x⟩)

include proj kernel in
theorem extendSection (surj : Function.Surjective p) :
    ∃ (s : H → T) (hs : ∀ a, p (s a) = a)
      (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
        change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q),
      D.sectionLift q p κ s hs φ hμ = ψ ∧
      ∀ a x, p x = a → ψ x = D.zeroSection q (φ a) → s a = x := by
  have pick (a : H) : ∃ x, p x = a ∧ (ψ x).value = 0 := by
    obtain ⟨y,hy⟩ := surj a
    let z := κ.symm (-(ψ y).value)
    refine ⟨z.val+y,by rw [map_add,show p z.val = 0 from z.property,zero_add,hy],?_⟩
    rw [map_add,kernel,add_value]
    change κ z + (ψ y).value + D.μ 0 _ _ = 0
    rw [D.zero,add_zero,show κ z = -(ψ y).value from κ.apply_symm_apply _,neg_add_cancel]
  choose s hs hz using pick
  have coord (a : H) (x : T) (e : p x = a) :
      κ ⟨x-s a,by change p _ = 0; rw [map_sub,e,hs,sub_self]⟩ = (ψ x).value := by
    let z : p.ker := ⟨x-s a,by change p _ = 0; rw [map_sub,e,hs,sub_self]⟩
    have eq : z.val + s a = x := sub_add_cancel _ _
    have he := congrArg (fun t => (ψ t).value) eq
    change (ψ (z.val+s a)).value = (ψ x).value at he
    rw [map_add,kernel,add_value,hz] at he
    change κ z + 0 + D.μ 0 _ _ = _ at he
    rw [D.zero,add_zero,add_zero] at he
    exact he
  have law (a b : H) := coord (a+b) (s a+s b) (by rw [map_add,hs,hs])
  simp only [map_add,add_value,hz,proj,hs,zero_add] at law
  refine ⟨s,hs,law,?_,?_⟩
  · apply AddMonoidHom.ext
    intro x
    apply Point.ext
    · exact (proj x).symm
    · exact coord (p x) x rfl
  · intro a x hx he
    have eq := coord a x hx
    rw [he] at eq
    change κ _ = 0 at eq
    rw [← map_zero κ] at eq
    exact (sub_eq_zero.mp (congrArg Subtype.val (κ.injective eq))).symm

#print axioms extendSection
end Q484.Height.SigmaExtension

