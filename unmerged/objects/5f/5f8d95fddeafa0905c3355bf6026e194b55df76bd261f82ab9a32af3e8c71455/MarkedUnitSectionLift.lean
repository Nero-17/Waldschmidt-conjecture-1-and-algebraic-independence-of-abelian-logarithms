import Q484.HeightFull.MarkedUnitSigma

namespace Q484.Height.SigmaExtension

variable {B F T H : Type} [AddCommGroup B] [Field F] [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)
    (hμ : ∀ a b, κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q)

include hμ in
def sectionLift : T →+ D.Point q :=
  AddMonoidHom.mk' (fun y => ⟨φ (p y), κ ⟨y-s (p y), by
    change p _ = 0
    rw [map_sub,hs,sub_self]⟩⟩) (by
      intro x y
      apply Point.ext
      · exact (congrArg φ (map_add p x y)).trans (map_add φ _ _)
      · rw [add_value]
        dsimp only
        rw [← hμ, ← map_add, ← map_add]
        apply congrArg κ
        apply Subtype.ext
        simp only [AddSubgroup.coe_add,map_add]
        abel)

theorem sectionLift_base (y : T) :
    (D.sectionLift q p κ s hs φ hμ y).base = φ (p y) := rfl

theorem sectionLift_value (y : T) :
    (D.sectionLift q p κ s hs φ hμ y).value =
      κ ⟨y-s (p y), by change p _ = 0; rw [map_sub,hs,sub_self]⟩ := rfl

theorem sectionLift_section (a : H) :
    D.sectionLift q p κ s hs φ hμ (s a) = D.zeroSection q (φ a) := by
  apply Point.ext
  · exact congrArg φ (hs a)
  · rw [sectionLift_value]
    change κ _ = 0
    rw [← map_zero κ]
    apply congrArg κ
    apply Subtype.ext
    change s a - s (p (s a)) = 0
    rw [hs,sub_self]

theorem sectionLift_kernel (x : p.ker) :
    D.sectionLift q p κ s hs φ hμ x.val = ⟨0,κ x⟩ := by
  have hz : p x.val = 0 := x.property
  have h₀ : s 0 = 0 := by
    have h := hμ 0 0
    rw [map_zero,D.zero,← map_zero κ] at h
    have hh := congrArg Subtype.val (κ.injective h)
    change s 0 + s 0 - s (0+0) = 0 at hh
    simpa using hh
  apply Point.ext
  · exact (congrArg φ hz).trans (map_zero φ)
  · rw [sectionLift_value]
    apply congrArg κ
    apply Subtype.ext
    change x.val - s (p x.val) = x.val
    rw [hz,h₀,sub_zero]

#print axioms sectionLift
#print axioms sectionLift_section
#print axioms sectionLift_kernel
end Q484.Height.SigmaExtension
