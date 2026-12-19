import Q484.Curve.SectionTwelveSplitGroupN7
import Q484.Curve.SectionTwelveHighProductN7
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem sectionTwelveHighHomN7 {I : Type} (e : I → ℕ) (Bfac : I → AbelianVariety ℚ)
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (low : I → Prop)
    (U : Over (Spec (.of ℚ))) (t : U ⟶ P.variety)
    (hu : IsLimit (Fan.mk (f := fun j : {j : Σ i, Fin (e i) // ¬ low j.1} =>
      (Bfac j.val.1).variety) U (fun j => t ≫ ρ j.val)))
    (Z : Over (Spec (.of ℚ))) [GrpObj Z] (f : Z ⟶ U) [IsMonHom (f ≫ t)] :
    ∃ (_ : GrpObj U) (_ : IsCommMonObj U), IsMonHom f ∧
      ∀ j : {j : Σ i, Fin (e i) // ¬ low j.1}, IsMonHom (t ≫ ρ j.val) := by
  classical
  obtain ⟨r,mr,_,hr⟩ := stollProductIdempotent e Bfac P ρ h (fun i => ¬ low i)
  let s := Fan.IsLimit.lift hu (fun j => ρ j.val)
  have hs (j : {j : Σ i, Fin (e i) // ¬ low j.1}) :
      s ≫ t ≫ ρ j.val = ρ j.val := Fan.IsLimit.fac hu (fun j => ρ j.val) j
  have hi (j : {j : Σ i, Fin (e i) // ¬ low j.1}) :
      (t ≫ r) ≫ ρ j.val = t ≫ ρ j.val := by
    rcases j with ⟨⟨i,b⟩,hi⟩
    rw [Category.assoc,hr,if_pos hi]
  have hts : (t ≫ r) ≫ s = 𝟙 U := by
    apply Fan.IsLimit.hom_ext hu
    intro j
    change ((t ≫ r) ≫ s) ≫ t ≫ ρ j.val = (𝟙 U) ≫ t ≫ ρ j.val
    rw [Category.assoc,hs j,Category.id_comp,hi j]
  have hst : s ≫ t ≫ r = r := by
    apply Fan.IsLimit.hom_ext h
    rintro ⟨i,b⟩
    change (s ≫ t ≫ r) ≫ ρ ⟨i,b⟩ = r ≫ ρ ⟨i,b⟩
    rw [Category.assoc,Category.assoc,hr]
    by_cases hl : ¬ low i
    · rw [if_pos hl]
      exact hs ⟨⟨i,b⟩,hl⟩
    · rw [if_neg hl,MonObj.comp_one,MonObj.comp_one]
  obtain ⟨gu,cu,mt⟩ := sectionTwelveSplitGroupN7 (t ≫ r) s hts r hst
  have proj (j : {j : Σ i, Fin (e i) // ¬ low j.1}) : IsMonHom (t ≫ ρ j.val) := by
    rw [← hi j]
    infer_instance
  refine ⟨gu,cu,?_,proj⟩
  apply isMonHom_of_additive
  intro S x y
  change (x.toMul * y.toMul) ≫ f = (x.toMul ≫ f) * (y.toMul ≫ f)
  apply Fan.IsLimit.hom_ext hu
  intro j
  have mf : IsMonHom (f ≫ t ≫ ρ j.val) := by rw [← Category.assoc]; infer_instance
  change ((x.toMul * y.toMul) ≫ f) ≫ t ≫ ρ j.val =
    ((x.toMul ≫ f) * (y.toMul ≫ f)) ≫ t ≫ ρ j.val
  rw [Category.assoc,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc]

#print axioms sectionTwelveHighHomN7
end Q484.Curve
