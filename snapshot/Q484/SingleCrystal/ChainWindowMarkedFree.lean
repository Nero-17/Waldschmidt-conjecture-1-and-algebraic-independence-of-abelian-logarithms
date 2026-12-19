import Q484.HeightFull.MarkedArchClassical
import Q484.HeightComplex.FactorModeColumns

namespace Q484.HeightFull.MarkedArchClassical
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height
open scoped CategoryTheory.MonObj Classical
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

theorem windowZeros (z : ℂ) : data.S z = 0 ↔ ∃ k, z = FW.period data.periods k := by
  rw [data.hz, data.exactness]
  exact ⟨fun ⟨k,h⟩ => ⟨k,h.symm.trans (data.eq k)⟩,
    fun ⟨k,h⟩ => ⟨k,(data.eq k).trans h.symm⟩⟩

theorem windowPeriod (k : ℤ × ℤ) : data.projC (FW.period data.periods k) = 0 :=
  (data.exactness _).mpr ⟨k,data.eq k⟩

#print axioms windowZeros
#print axioms windowPeriod
end Q484.HeightFull.MarkedArchClassical

namespace Q484.Height
open MarkedProjection ComplexFactor
open scoped Classical
variable {I : Type} [Fintype I] [LinearOrder I]
local notation "Idx" => (I ⊕ (Bool × Fin 2))

theorem chainWindowMarkedFree (E₀ : Idx → EllipticChart (Labels (upperMarks (I := I))))
    {G : Idx → Type*} [∀ i, AddCommGroup (G i)] (π : ∀ i, ℂ →+ G i)
    {H : Type*} [AddCommGroup H] (P : I → H) (ind : LinearIndependent ℤ P)
    (φ : ∀ i : I, G (.inl i) →+ H)
    (labels : ∀ i (j : upperMarks i), φ i (π (.inl i) ((E₀ (.inl i)).q (.inl i) j)) = P j.val) :
    ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)) := by
  rintro (i | b)
  · have sub : LinearIndependent ℤ (fun j : upperMarks i => P j.val) :=
      ind.comp Subtype.val Subtype.val_injective
    change LinearIndependent ℤ (fun j : upperMarks i => π (.inl i) ((E₀ (.inl i)).q (.inl i) j))
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    apply Fintype.linearIndependent_iff.mp sub a _ j
    have hz := congrArg (φ i) ha
    simpa only [map_sum,map_zsmul,labels,map_zero] using hz
  · letI : IsEmpty (Labels (upperMarks (I:=I)) (.inr b)) := inferInstanceAs (IsEmpty Empty)
    exact linearIndependent_empty_type
#print axioms chainWindowMarkedFree
end Q484.Height
