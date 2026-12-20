import Q484.HeightFull.FiniteKummerCD
import Q484.Mixed.FromProper

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry Q484.Readout Q484.Mixed
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
    (A B : AbelianVariety K) [AlgebraicGeometry.IsIntegral A.variety.left]
    (R : A.points) (e : A.pointsOver L ≃+ (I → B.pointsOver L))
    (π : I → (A.variety ⟶ B.variety)) (ι : I → (B.variety ⟶ A.variety))
    (proj : ∀ x i, (e x i).toMul = x.toMul ≫ π i)
    (incl : ∀ i (y : B.pointsOver L), (e.symm (Pi.single i y)).toMul = y.toMul ≫ ι i)

def markedEndIndependent (P : I → B.pointsOver L) : Prop :=
  ∀ D : I → (B.pointsOver L →+ B.pointsOver L),
    (∀ i, ∃ u : B.variety ⟶ B.variety, ∀ x, (D i x).toMul = x.toMul ≫ u) →
    (∑ i, D i (P i)) = 0 → ∀ i, D i = 0

include proj incl in
theorem cd_end_intersection
    (ind : markedEndIndependent B (e (A.extend L R)))
    (f : productPoints A Unit L →+ productPoints A Unit L)
    (hf : f ∈ cdEndos A L) (hR : f (A.extend L R, 0) = 0) :
    ∀ a : A.pointsOver L, f (a, 0) = 0 := by
  obtain ⟨φ,hφ⟩ := hf
  let g : A.pointsOver L →+ A.pointsOver L :=
    (AddMonoidHom.fst _ _).comp (f.comp (AddMonoidHom.inl _ _))
  let ψ := cdInclude A ≫ φ ≫ Limits.prod.fst
  have hg (x : A.pointsOver L) : (g x).toMul = x.toMul ≫ ψ := by
    dsimp only [ψ]
    rw [← Category.assoc, cdInclude_points, ← Category.assoc, ← hφ]
    exact (Limits.prod.lift_fst _ _).symm
  intro a
  apply Prod.ext
  · change g a = 0
    apply e.injective
    rw [map_zero]
    funext j
    let d : (I → B.pointsOver L) →+ B.pointsOver L :=
      (Pi.evalAddMonoidHom _ j).comp (e.toAddMonoidHom.comp (g.comp e.symm.toAddMonoidHom))
    let D := fun i => d.comp (Pi.singleAddMonoidHom (fun _ : I => B.pointsOver L) i)
    have sum (x : A.pointsOver L) : ∑ i, D i (e x i) = e (g x) j := by
      change ∑ i, d (Pi.single i (e x i)) = _
      rw [← map_sum, Finset.univ_sum_single]
      change e (g (e.symm (e x))) j = _
      rw [e.symm_apply_apply]
    have hD : ∀ i, D i = 0 := by
      apply ind D
      · intro i
        refine ⟨ι i ≫ ψ ≫ π j, fun y => ?_⟩
        change (e (g (e.symm (Pi.single i y))) j).toMul = _
        rw [proj,hg,incl,Category.assoc,Category.assoc]
      · have h0 : g (A.extend L R) = 0 := congrArg Prod.fst hR
        rw [sum,h0,map_zero]
        rfl
    rw [← sum]
    simp [hD]
  · let t : A.pointsOver L →+ Additive (Unit → Lˣ) :=
      (AddMonoidHom.snd _ _).comp (f.comp (AddMonoidHom.inl _ _))
    have ht : t = 0 := by
      apply fromProper_over_zero A Unit (cdInclude A ≫ φ ≫ Limits.prod.snd)
      intro x
      rw [← Category.assoc,cdInclude_points,← Category.assoc,← hφ]
      exact Limits.prod.lift_snd _ _
    exact DFunLike.congr_fun ht a

#print axioms cd_end_intersection
end
end Q484.Height
