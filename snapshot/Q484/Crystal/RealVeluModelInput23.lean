import Q484.Crystal.RealVeluGroundModel23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height WeierstrassCurve.Affine
open scoped Classical

theorem firstDeuringRealVeluModelInput23 (F : Type) [Field F]
    {L I : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite I]
    [DecidableEq L] (B : ValuationSubring L)
    (W : I → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    [∀ i, Finite {P : Point ((W i).map B.toSubring.subtype) // (4900 : ℕ) • P = 0}] :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
    ∃ E : I → WeierstrassCurve.Affine D, (∀ i, (E i).IsElliptic) ∧
      (∀ i, (W i).map B.toSubring.subtype = (E i).baseChange L) ∧
      ∀ i (P : Point ((W i).map B.toSubring.subtype)), (4900 : ℕ) • P = 0 →
        ∀ b, ∃ a : D, algebraMap D L a = affineCoords _ P b := by
  classical
  let V := fun i => (W i).map B.toSubring.subtype
  let c : I → Fin 5 → L := fun i => ![(V i).a₁,(V i).a₂,(V i).a₃,(V i).a₄,(V i).a₆]
  obtain ⟨D,dim,coeff,ground⟩ := firstDeuringRealVeluGroundModel23 F V c
  choose d hd using coeff
  let E : I → WeierstrassCurve D := fun i => ⟨d i 0,d i 1,d i 2,d i 3,d i 4⟩
  have he (i : I) : V i = (E i).map (algebraMap D L) := by
    ext
    · exact (hd i 0).symm
    · exact (hd i 1).symm
    · exact (hd i 2).symm
    · exact (hd i 3).symm
    · exact (hd i 4).symm
  refine ⟨D,dim,E,?_,he,ground⟩
  intro i
  constructor
  apply isUnit_iff_ne_zero.mpr
  intro h
  have ne := (V i).isUnit_Δ.ne_zero
  rw [he i,WeierstrassCurve.map_Δ,h,map_zero] at ne
  exact ne rfl

#print axioms firstDeuringRealVeluModelInput23
end Q484.Crystal.NeroFirstCopy