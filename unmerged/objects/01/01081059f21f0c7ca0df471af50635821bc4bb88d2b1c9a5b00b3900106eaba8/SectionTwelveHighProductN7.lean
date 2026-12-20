import Q484.Curve.SectionTwelveFourDescent
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem sectionTwelveHighProductN7 {I : Type} (e : I → ℕ) (Bfac : I → AbelianVariety ℚ)
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (low : I → Prop) [DecidablePred low] (r : P.variety ⟶ P.variety)
    (hr : ∀ i b, r ≫ ρ ⟨i,b⟩ = if ¬ low i then ρ ⟨i,b⟩ else 1)
    (T : Over (Spec (.of ℚ))) (t : T ⟶ P.variety) (s : P.variety ⟶ T)
    (hst : s ≫ t = r) (hts : t ≫ s = 𝟙 T) :
    Nonempty (IsLimit (Fan.mk (f := fun j : {j : Σ i, Fin (e i) // ¬ low j.1} =>
      (Bfac j.val.1).variety) T (fun j => t ≫ ρ j.val))) := by
  classical
  let J := Σ i, Fin (e i)
  let High := {j : J // ¬ low j.1}
  let B' : High → Over (Spec (.of ℚ)) := fun j => (Bfac j.val.1).variety
  let d (c : Fan B') : ∀ j : J, c.pt ⟶ (Bfac j.1).variety := fun j =>
    if hj : ¬ low j.1 then c.proj ⟨j,hj⟩ else 1
  have tr : t ≫ r = t := by rw [← hst,← Category.assoc,hts,Category.id_comp]
  refine ⟨Fan.IsLimit.mk _ (fun c => Fan.IsLimit.lift h (d c) ≫ s) ?_ ?_⟩
  · intro c j
    rcases j with ⟨⟨i,b⟩,hi⟩
    change (Fan.IsLimit.lift h (d c) ≫ s) ≫ t ≫ ρ ⟨i,b⟩ = c.proj ⟨⟨i,b⟩,hi⟩
    rw [Category.assoc,← Category.assoc s t,hst,hr,if_pos hi]
    exact (Fan.IsLimit.fac h (d c) ⟨i,b⟩).trans (by simp [d,hi])
  · intro c m hm
    have eq : m ≫ t = Fan.IsLimit.lift h (d c) := by
      apply Fan.IsLimit.hom_ext h
      rintro ⟨i,b⟩
      change (m ≫ t) ≫ ρ ⟨i,b⟩ = Fan.IsLimit.lift h (d c) ≫ ρ ⟨i,b⟩
      refine Eq.trans ?_ (Fan.IsLimit.fac h (d c) ⟨i,b⟩).symm
      by_cases hi : low i
      · have tz : t ≫ ρ ⟨i,b⟩ = 1 := by
          rw [← tr,Category.assoc,hr,if_neg (not_not.mpr hi),MonObj.comp_one]
        rw [Category.assoc,tz,MonObj.comp_one]
        simp [d,hi]
      · rw [Category.assoc]
        have H : m ≫ t ≫ ρ ⟨i,b⟩ = c.proj ⟨⟨i,b⟩,hi⟩ := hm ⟨⟨i,b⟩,hi⟩
        simpa [d,hi] using H
    rw [← eq,Category.assoc,hts]
    exact (Category.comp_id m).symm

#print axioms sectionTwelveHighProductN7
end Q484.Curve
