import Q484.CrystalFull.Descend72DegreeSource33
import Q484.CrystalFull.Descend72Obstruction32

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries IsLocalRing WeierstrassCurve


theorem descend72ObstructionCard34 (p : ℕ) [Fact p.Prime] (t n r : ℤ)
    (h : t ^ 2 < 4 * n) :
    ∃ m : ℤ, m ≡ r [ZMOD (p : ℤ)] ∧
      0 < m ^ 2 + t * m + n ∧
      m ^ 2 + t * m + n ≡ r ^ 2 + t * r + n [ZMOD (p : ℤ)] ∧
    ∀ {A L O : Type*} [CommRing A] [IsLocalRing A]
    [Field L] [Ring O] (T : WeierstrassCurve A)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (f : PowerSeries (ResidueField A) →+* L)
    (E : WeierstrassCurve L)
    (hE : ((sliceLine (T.map (residue A)) l).map Polynomial.coeToPowerSeries.ringHom).map f = E)
    (Hom : WeierstrassCurve L → Type*) (deg : ∀ U, Hom U → ℤ)
    (post : ∀ U (e : VariableChange L), Hom U → Hom (e • U))
    (iso_degree : ∀ U e q, deg (e • U) (post U e q) = deg U q)
    (act : O → Hom E) (full : Function.Surjective act)
    (scalar : ∀ x : O, ∃ m : ℤ, x = (m : O))
    (square : ∀ m : ℤ, deg E (act (m : O)) = m ^ 2)
    (q : Hom ((W.map (PowerSeries.map (residue A))).map f))
    {P Q S : Type*} [AddGroup P] [AddGroup Q]
    (φ : P →+ Q) (b : Q), (φ ⁻¹' ({b} : Set Q)).Nonempty →
    (φ.ker ≃ S) → (Nat.card S : ℤ) = m ^ 2 + t * m + n →
    deg _ q = (Nat.card (φ ⁻¹' ({b} : Set Q)) : ℤ) →
    ∀ v : Fin 5 → PowerSeries (ResidueField A),
      (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift ((T.map C).map (PowerSeries.map (residue A))) l PowerSeries.X → False := by
  obtain ⟨m,hm,pos,cong,avoid⟩ := descend72DegreeSource33 p t n r h
  refine ⟨m,hm,pos,cong,?_⟩
  intro A L O _ _ _ _ T W l f E hE Hom deg post iso_degree act full scalar square q
  intro P Q S _ _ φ b hb e card hd
  exact descend72Obstruction32 T W l f E hE Hom deg post iso_degree act full scalar square q
    (avoid φ b hb e card _ hd)

#print axioms descend72ObstructionCard34
end Q484.CrystalFull
