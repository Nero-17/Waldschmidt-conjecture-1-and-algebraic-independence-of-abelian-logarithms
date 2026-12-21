import Q484.Crystal.RealVeluGroundField23
import Q484.Crystal.RealVeluFixed23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height WeierstrassCurve.Affine

/-- One extension contains all source and target coordinates at once. -/
theorem firstDeuringRealVeluGroundModel23 (F : Type) [Field F]
    {L I : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite I]
    [DecidableEq L]
    (E : I → WeierstrassCurve.Affine L) [∀ i, (E i).IsElliptic]
    [∀ i, Finite {P : Point (E i) // (4900 : ℕ) • P = 0}]
    (coeff : I → Fin 5 → L) :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
      (∀ i b, ∃ a : D, algebraMap D L a = coeff i b) ∧
      ∀ i (P : Point (E i)), (4900 : ℕ) • P = 0 →
        ∀ b, ∃ a : D, algebraMap D L a = affineCoords (E i) P b := by
  classical
  let G : I ⊕ (I × Fin 5) → Type := Sum.elim (fun i => Point (E i)) (fun _ => ZMod 1)
  letI group : ∀ j, AddCommGroup (G j) := by
    rintro (i|p)
    · change AddCommGroup (Point (E i))
      infer_instance
    · change AddCommGroup (ZMod 1)
      infer_instance
  letI : ∀ j, Finite {P : G j // (4900 : ℕ) • P = 0} := by
    rintro (i|p)
    · change Finite {P : Point (E i) // (4900 : ℕ) • P = 0}
      infer_instance
    · change Finite {P : ZMod 1 // (4900 : ℕ) • P = 0}
      infer_instance
  let read : ∀ j, G j → Bool → L := by
    rintro (i|p)
    · exact fun P b => affineCoords (E i) P b
    · exact fun _ _ => coeff p.1 p.2
  obtain ⟨D,dim,h⟩ := firstDeuringRealVeluGroundField23 F G read
  refine ⟨D,dim,?_,?_⟩
  · intro i b
    exact h (.inr (i,b)) 0 (smul_zero _) false
  · intro i P hp b
    exact h (.inl i) P hp b

#print axioms firstDeuringRealVeluGroundModel23
end Q484.Crystal.NeroFirstCopy
