import Q484.Unnumbered.OmegaTranslatedChartN6
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
set_option maxHeartbeats 2400000
local notation "Ω" => AlgebraicClosure ℚ

private theorem cancelChartTranslation {G T : Type} [AddCommGroup G] [AddCommGroup T]
    (r : G ≃+ T) (u : G) (b : T) : r (r.symm (-b) + u) + b = r u := by
  rw [map_add, r.apply_symm_apply]
  abel

theorem omegaExactChartN6 [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E) [IsIntegral (powerBaseObject E).variety.left] :
    let A := powerBaseObject E
    ∃ (U : A.variety.left.Opens) (_ : genericPoint A.variety.left ∈ U)
      (s : Fin 3 → Γ(A.variety.left,U)),
      ∀ (u : A.points) (hu : pointSupport A.variety u.toMul ∈ U),
        let p := fun i => sectionValue U (s i) u.toMul.left hu
        p 2 ≠ 0 ∧ (descentProjective Ω).Nonsingular p ∧
          Point.toAffine (descentProjective Ω) p =
            c.coordinates.t Ω ((extendedPoints E).symm u) := by
  intro A
  obtain ⟨U,hu,s,b,h⟩ := omegaTranslatedChartN6 E c
  let x : A.points := (extendedPoints E) ((c.coordinates.t Ω).symm (-b))
  let g := (pointTranslation x).left
  let V := g ⁻¹ᵁ U
  have hv : genericPoint A.variety.left ∈ V := by
    obtain ⟨ch,alg,y,hf,_⟩ := omegaSections E c
    let F := A.variety.left.functionField
    have he : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint A.variety.left := by
      rw [hf, Subsingleton.elim (α := PrimeSpectrum F) (⊥ : PrimeSpectrum F)
        (IsLocalRing.closedPoint (A.variety.left.presheaf.stalk (genericPoint A.variety.left)))]
      exact Scheme.fromSpecStalk_closedPoint
    have hg := translation_generic_point E y he x
    change g (y.toMul.left (⊥ : PrimeSpectrum F)) = genericPoint A.variety.left at hg
    rw [he] at hg
    change g (genericPoint A.variety.left) ∈ U
    rw [hg]
    exact hu
  refine ⟨V,hv,fun i => g.appLE U V le_rfl (s i),?_⟩
  intro u hu'
  have he : u.toMul ≫ pointTranslation x = (x+u).toMul := by
    let t : A.variety ⟶ fieldSource Ω := Over.homMk A.variety.hom (Category.comp_id _)
    have ht : u.toMul ≫ t = 𝟙 _ := Over.OverMorphism.ext (Over.w u.toMul)
    change u.toMul ≫ ((t ≫ x.toMul) * 𝟙 _) = (x+u).toMul
    rw [MonObj.comp_mul, ← Category.assoc, ht, Category.id_comp, Category.comp_id]
    rfl
  have hg : u.toMul.left ≫ g = (x+u).toMul.left := congrArg Over.Hom.left he
  have hw : pointSupport A.variety (x+u).toMul ∈ U := by
    change (x+u).toMul.left (⊥ : PrimeSpectrum Ω) ∈ U
    rw [← hg]
    exact hu'
  have heq : (fun i => sectionValue V (g.appLE U V le_rfl (s i)) u.toMul.left hu') =
      (fun i => sectionValue U (s i) (x+u).toMul.left hw) := by
    funext i
    refine (sectionValue_pullLE g U V le_rfl (s i) u.toMul.left hu').trans ?_
    simp only [hg]
  have hh := h (x+u) hw
  have hx : c.coordinates.t Ω ((extendedPoints E).symm (x+u)) + b =
      c.coordinates.t Ω ((extendedPoints E).symm u) := by
    let r := (extendedPoints E).symm.trans (c.coordinates.t Ω)
    exact cancelChartTranslation (G := A.points) r u b



  rw [hx] at hh
  intro p
  rw [show p = _ from heq]
  exact hh

#print axioms omegaExactChartN6
end
end Q484.Unnumbered


