import Q484.Unnumbered.OmegaRepN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
local notation "Ω" => AlgebraicClosure ℚ

theorem omegaSections (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left] :
    let X := (powerBaseObject E).variety
    let F := X.left.functionField
    ∃ (_ : CharZero F) (_ : Algebra Ω F) (y : (powerBaseObject E).pointsOver F),
      y.toMul.left = X.left.fromSpecStalk (genericPoint X.left) ∧
      (∃ (U : X.left.Opens) (h : genericPoint X.left ∈ U) (s : Fin 3 → Γ(X.left,U)),
        ∀ i, X.left.presheaf.germ U (genericPoint X.left) h (s i) =
          (c.rep F (omegaForget E y)).val i) ∧
      ∀ x : (powerBaseObject E).points,
        (c.rep F (omegaForget E (Additive.ofMul (y.toMul ≫ pointTranslation x)))).val ≈
          (descentProjective F).add
            (c.rep F (restrictPoints E.variety (ellipticFieldArrow (algebraMap Ω F))
              ((extendedPoints E).symm x))).val (c.rep F (omegaForget E y)).val := by
  intro X F
  let z := genericPoint X.left
  let f : Spec (.of F) ⟶ X.left := X.left.fromSpecStalk z
  let φ : Ω →+* F := (Spec.preimage (f ≫ X.hom)).hom
  letI : Algebra Ω F := φ.toAlgebra
  letI : CharZero F := ⟨by
    intro m n h
    apply Nat.cast_injective (R := Ω)
    apply φ.injective
    simpa only [map_natCast] using h⟩
  have hf : f ≫ X.hom = fieldSpecMap Ω F := (Spec.map_preimage (f ≫ X.hom)).symm
  let y : (powerBaseObject E).pointsOver F := Additive.ofMul (Over.homMk f hf)
  refine ⟨inferInstance, inferInstance, y, rfl, ?_, fun x => omegaTranslate E c x y⟩
  choose U hu s hs using fun i => X.left.presheaf.exists_germ_eq (x := z)
    ((c.rep F (omegaForget E y)).val i)
  let V : X.left.Opens := ⟨⋂ i, ((U i) : Set X.left),
    isOpen_iInter_of_finite (fun i => (U i).isOpen)⟩
  have hv : z ∈ V := Set.mem_iInter.mpr hu
  have hle (i) : V ≤ U i := fun _ hx => Set.mem_iInter.mp hx i
  refine ⟨V,hv,fun i => X.left.presheaf.map (homOfLE (hle i)).op (s i),?_⟩
  intro i
  exact (X.left.presheaf.germ_res_apply (homOfLE (hle i)) _ hv (s i)).trans (hs i)

#print axioms omegaSections
end
end Q484.Unnumbered

