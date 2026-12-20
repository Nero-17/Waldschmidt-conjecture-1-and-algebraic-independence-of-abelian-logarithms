import Q484.JointCrystal.Entry75DeuringDescent

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem entry75DeuringPoints {k L : Type*} [Field k] [Field L]
    [DecidableEq k] [DecidableEq L] [Algebra k L] [IsGalois k L] [IsAlgClosed L] [Infinite L]
    (V : WeierstrassCurve k) [V.IsElliptic] (T : Bool × Bool → MvPolynomial Bool k)
    (β : AddMonoid.End (V.map (algebraMap k L)).toAffine.Point)
    (graph : represents (V.map (algebraMap k L)) (MvPolynomial.map (algebraMap k L) ∘ T) β) :
    ∃! a : AddMonoid.End V.toAffine.Point, ∀ P,
      Point.map (W' := V.toAffine) (Algebra.ofId k L) (a P) =
        β (Point.map (W' := V.toAffine) (Algebra.ofId k L) P) := by
  let Y := V.map (algebraMap k L)
  let i : V.toAffine.Point →+ Y.toAffine.Point := Point.map (W' := V.toAffine) (Algebra.ofId k L)
  have inj : Function.Injective i := Point.map_injective (W' := V.toAffine) (Algebra.ofId k L)
  letI : Infinite Y.toAffine.Point := infinite_affine_points Y.toAffine
  have stable (P : V.toAffine.Point) : ∃ Q, i Q = β (i P) := by
    have hp : ∀ j, affineCoords Y.toAffine (i P) j ∈ Set.range (algebraMap k L) := by
      intro j
      refine ⟨affineCoords V.toAffine P j,?_⟩
      cases P with
      | zero => exact map_zero _
      | some x y h => cases j <;> rfl
    have h := entry75DeuringFixed V T Y β rfl graph (i P) hp
    generalize β (i P) = Q at h ⊢
    cases Q with
    | zero => exact ⟨0, map_zero i⟩
    | some x y hn =>
      have hx : x ∈ Set.range (algebraMap k L) := h false
      have hy : y ∈ Set.range (algebraMap k L) := h true
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨.some u v ((V.toAffine.map_nonsingular (algebraMap k L).injective u v).mp hn),rfl⟩
  choose a ha using stable
  let g : AddMonoid.End V.toAffine.Point :=
    { toFun := a
      map_zero' := inj (by rw [ha, map_zero, map_zero])
      map_add' := fun P Q => inj (by rw [ha, map_add, map_add, map_add, ha, ha]) }
  refine ⟨g,ha,?_⟩
  intro f hf
  exact AddMonoidHom.ext fun P => inj ((hf P).trans (ha P).symm)

#print axioms entry75DeuringPoints
end Q484.JointCrystal
