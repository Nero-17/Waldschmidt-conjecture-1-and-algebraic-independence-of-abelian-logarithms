import Q484.Height.RootReduction
import Q484.MixedFull.StdRoot
import Q484.MixedFull.Character

namespace Q484.Height

theorem chosenJointChar (d : ℕ) {F : Type} [Field F] [NumberField F] {N : ℕ} [NeZero N]
    (τ : F →ₐ[ℚ] ℂ) (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    let G := Multiplicative (Fin d → ZMod N)
    ∃ (ζ : F) (χ : G → G →* Fˣ), τ ζ = ZMod.stdAddChar (1 : ZMod N) ∧
      ζ ^ N = 1 ∧ Function.Injective χ ∧
      ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  have hμ : ∀ t : ℂˣ, t ^ N = 1 → ∃ u : Fˣ, Units.map τ.toRingHom.toMonoidHom u = t := by
    let f : ZMod N → killedBy N (Additive ℂˣ) := fun x =>
      ⟨Additive.ofMul (Units.map τ.toRingHom.toMonoidHom (root x).val.toMul), by
        change (Units.map τ.toRingHom.toMonoidHom (root x).val.toMul) ^ N = 1
        rw [← map_pow, show (root x).val.toMul ^ N = 1 from (root x).property, map_one]⟩
    have hinj : Function.Injective f := by
      intro x y h
      apply root.injective
      apply Subtype.ext
      change (root x).val.toMul = (root y).val.toMul
      apply Units.ext
      apply τ.injective
      exact congrArg (fun z : killedBy N (Additive ℂˣ) => (z.val.toMul : ℂ)) h
    let e := canonicalBettiRoot ℂ N (NeZero.ne N)
    have hs := Finite.surjective_of_injective (e ∘ f) (e.injective.comp hinj)
    intro t ht
    obtain ⟨a,ha⟩ := hs (e ⟨Additive.ofMul t,ht⟩)
    exact ⟨(root a).val.toMul, congrArg (fun z : killedBy N (Additive ℂˣ) => z.val.toMul)
      (e.injective ha)⟩
  obtain ⟨ζ,hζ,hroot⟩ := Q484.Mixed.stdRoot (F:=F) (Ω:=ℂ) (N:=N) hμ
  change τ ζ = _ at hζ
  obtain ⟨χ,hχ,_,hval⟩ := Q484.Mixed.divisionCharacter d τ.toRingHom ζ hζ hroot
  exact ⟨ζ,χ,hζ,hroot,hχ,hval⟩
#print axioms chosenJointChar
end Q484.Height
