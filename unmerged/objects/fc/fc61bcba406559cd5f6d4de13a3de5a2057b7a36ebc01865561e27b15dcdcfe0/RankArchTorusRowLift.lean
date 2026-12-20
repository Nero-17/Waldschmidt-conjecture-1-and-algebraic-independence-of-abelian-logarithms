import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height

theorem rankArchTorusRowLift {A B T F : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] [Field F] (D : SigmaExtension A F) (φ : B ≃+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (hμ : ∀ u v, κ ⟨S u + S v - S (u+v), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ u) (φ v) (φ b)) :
    let ψ := D.sectionLift (φ b) p κ S hs φ.toAddMonoidHom hμ
    (∀ y, (ψ y).base = φ (p y)) ∧
    (∀ a, ψ (κ.symm a).val = ⟨0,a⟩) ∧
    (∀ u, ψ (S u) = D.zeroSection (φ b) (φ u)) := by
  refine ⟨fun _ => rfl,?_,D.sectionLift_section (φ b) p κ S hs φ.toAddMonoidHom hμ⟩
  intro a
  have eq := D.sectionLift_kernel (φ b) p κ S hs φ.toAddMonoidHom hμ (κ.symm a)
  rw [κ.apply_symm_apply] at eq
  exact eq

#print axioms rankArchTorusRowLift
end Q484.Height
