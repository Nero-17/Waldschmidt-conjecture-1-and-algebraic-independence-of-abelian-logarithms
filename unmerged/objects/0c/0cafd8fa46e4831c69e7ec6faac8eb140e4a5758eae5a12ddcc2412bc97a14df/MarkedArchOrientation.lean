import Q484.HeightFull.MarkedArchClassical
import Q484.HeightFull.TwistValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
noncomputable section
private def swapPeriods : ℤ × ℤ →+ ℤ × ℤ where
  toFun := Prod.swap
  map_zero' := rfl
  map_add' := by intros; rfl

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : K}
    (d : MarkedArchClassical E e s c g₂)

def markedArchSwap : MarkedArchClassical E e s c g₂ :=
  { d with
    Λ := d.Λ.comp swapPeriods
    quasi := d.quasi.comp swapPeriods
    periods := ⟨d.periods.b,d.periods.a, fun x y h =>
      (d.periods.independent y x ((add_comm _ _).trans h)).symm⟩
    eq := by
      intro k
      change d.Λ (k.2,k.1) = _
      rw [d.eq]
      exact add_comm _ _
    exactness := by
      intro z
      rw [d.exactness]
      constructor
      · rintro ⟨⟨a,b⟩,h⟩
        exact ⟨(b,a),h⟩
      · rintro ⟨k,h⟩
        exact ⟨swapPeriods k,h⟩
    h := ⟨d.h.zero,d.h.one,d.h.simple,d.h.diff,fun k => d.h.shift (swapPeriods k)⟩
    periodV := fun k => d.periodV (swapPeriods k) }

theorem markedArchSwap_det :
    (twistPeriods (markedArchSwap d).Λ (markedArchSwap d).quasi).det =
      -(twistPeriods d.Λ d.quasi).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  exact (neg_sub _ _).symm

theorem markedArchChooseOrientation
    (legendre : d.quasi (1,0) * d.Λ (0,1) - d.quasi (0,1) * d.Λ (1,0) = twistTau ∨
      d.quasi (1,0) * d.Λ (0,1) - d.quasi (0,1) * d.Λ (1,0) = -twistTau) :
    ∃ r : MarkedArchClassical E e s c g₂, (r = d ∨ r = markedArchSwap d) ∧
      (twistPeriods r.Λ r.quasi).det = twistTau := by
  rcases legendre with h | h
  · refine ⟨markedArchSwap d,Or.inr rfl,?_⟩
    rw [markedArchSwap_det,Matrix.det_fin_two,← h]
    change -(d.Λ (1,0) * d.quasi (0,1) - d.Λ (0,1) * d.quasi (1,0)) = _
    ring
  · refine ⟨d,Or.inl rfl,twistPeriods_det _ _ ?_⟩
    change _ = twistTau
    rw [← neg_inj,← h]
    ring
#print axioms markedArchChooseOrientation
end
end Q484.HeightFull
