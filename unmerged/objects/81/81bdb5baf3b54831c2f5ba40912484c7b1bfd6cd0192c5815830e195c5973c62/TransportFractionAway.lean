import Q484.CrystalFull.TransportFractionAll
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R B U : Type u} [CommRing R] [CommRing B] [CommRing U]
  [Algebra R B] [Algebra R U] [Algebra B U] [IsScalarTower R B U]
theorem transport_fraction_away (s : Fin 2 → B) (d : B) [IsLocalization.Away d U]
    (gen : ∀ z : B, ∃ P : MvPolynomial (Fin 2) R, eval₂ (algebraMap R B) s P = z)
    (t : Fin 2 → U) :
    ∃ P D : Fin 2 → MvPolynomial (Fin 2) R,
    let a := algebraMap B U ∘ s
    (∀ i, t i * eval₂ (algebraMap R U) a (D i) = eval₂ (algebraMap R U) a (P i)) ∧
    (∀ i, IsUnit (eval₂ (algebraMap R U) a (D i))) := by
  have ev (T : MvPolynomial (Fin 2) R) :
      eval₂ (algebraMap R U) (algebraMap B U ∘ s) T =
      algebraMap B U (eval₂ (algebraMap R B) s T) := by
    have e : eval₂Hom (algebraMap R U) (algebraMap B U ∘ s) =
        (algebraMap B U).comp (eval₂Hom (algebraMap R B) s) := by
      ext <;> simp [IsScalarTower.algebraMap_apply R B U]
    exact DFunLike.congr_fun e T
  have h (i : Fin 2) : ∃ P D : MvPolynomial (Fin 2) R,
      t i * eval₂ (algebraMap R U) (algebraMap B U ∘ s) D =
        eval₂ (algebraMap R U) (algebraMap B U ∘ s) P ∧
      IsUnit (eval₂ (algebraMap R U) (algebraMap B U ∘ s) D) := by
    obtain ⟨⟨x,y⟩,hx⟩ := IsLocalization.surj (Submonoid.powers d) (t i)
    obtain ⟨P,hP⟩ := gen x
    obtain ⟨D,hD⟩ := gen y
    refine ⟨P,D,?_⟩
    rw [ev,ev,hD,hP]
    exact ⟨hx,IsLocalization.map_units U y⟩
  choose P D eq hd using h
  exact ⟨P,D,eq,hd⟩
#print axioms transport_fraction_away
end Q484.Crystal
