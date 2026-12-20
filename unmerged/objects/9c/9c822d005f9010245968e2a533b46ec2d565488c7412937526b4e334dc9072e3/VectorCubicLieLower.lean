import Q484.HeightFull.VectorCubicClassical
import Q484.HeightFull.VectorCubicInfinity
import Q484.Local.SmoothDimension
import Q484.Projection.Integral

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.AddFibre Order TopologicalSpace
open scoped CategoryTheory.MonObj ENat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem vectorLieOpenLower {K : Type} [Field K] (A : AbelianVariety K)
    (U : A.variety.left.Opens) (x y : A.variety.left) (hx : x ∉ U) (hy : y ∈ U) :
    1 ≤ Module.finrank K (lieSpace A.variety A.origin) := by
  letI := Q484.Projection.abelian_integral A
  let P : IrreducibleCloseds A.variety.left :=
    ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
  let T : IrreducibleCloseds A.variety.left :=
    ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  have hs : ({x} : Set A.variety.left) ⊆ (U : Set A.variety.left)ᶜ :=
    Set.singleton_subset_iff.mpr hx
  have hlt : P < T := by
    refine lt_of_le_not_ge (fun _ _ => Set.mem_univ _) ?_
    intro h
    exact closure_minimal hs U.isOpen.isClosed_compl (h (show y ∈ T from Set.mem_univ _)) hy
  have ht := (height_le_krullDim T).trans (Q484.Local.smoothDimension A)
  have hd : height T ≤ (Module.finrank K (lieSpace A.variety A.origin) : ℕ∞) := by
    exact_mod_cast ht
  have hp : (1 : ℕ∞) ≤ height T := by
    simpa using (add_le_add (show (0 : ℕ∞) ≤ height P from bot_le) (le_refl (1 : ℕ∞))).trans
      (height_add_one_le hlt)
  exact_mod_cast hp.trans hd

variable {K : Type} [Field K] [Algebra K ℂ] (a b : K) [GrpObj (vectorCubic a b)]
    [IsCommMonObj (vectorCubic a b)] [Smooth (vectorCubic a b).hom]
    (connected : ConnectedSpace ↥(Limits.pullback (vectorCubic a b).hom
      (fieldSpecMap K (AlgebraicClosure K)) : Scheme.{0}))

include connected in
theorem vectorCubicLieLower :
    let A := vectorCubicAbelianClassical a b connected
    1 ≤ Module.finrank K (lieSpace A.variety A.origin) := by
  let A := vectorCubicAbelianClassical a b connected
  obtain ⟨e,hi,he,image⟩ := vectorCubicClassical a b connected
  obtain ⟨t,ht,eq⟩ := vectorCubicInfinity (A := A) e a b he image
  have hz : ¬inChart (t.toMul.left ≫ e) 2 := by
    intro hm
    apply (affineCoord_ne (t.toMul.left ≫ e) 1 ht 2).mpr hm
    exact (chartEval e 1 t.toMul ht 2).symm.trans (congrFun eq 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K ℂ b) (show 0 < 2 by decide)
  obtain ⟨v,hv,_⟩ := vectorPlaneOnto (A := A) e a b he image 0 y (by simp [hy])
  exact vectorLieOpenLower A (e ⁻¹ᵁ U K 2) (t.toMul.left (⊥ : PrimeSpectrum ℂ))
    (v.toMul.left (⊥ : PrimeSpectrum ℂ)) hz hv

#print axioms vectorCubicLieLower
end Q484.HeightFull

