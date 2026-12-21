import Q484.HeightFull.DescendOpenAction
import Q484.HeightFull.DescendGraphCompose
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem descendOpenLaw {R S T D P B : Scheme.{0}} (β : S ⟶ R) (z : T ⟶ R) (v : D ⟶ R)
    (u : B ⟶ S) (s : B ⟶ T) (p : P ⟶ B) (q : P ⟶ D)
    {I : Type} (V : I → T.Opens) (h : s ≫ z = u ≫ β) (hp : IsPullback p q (s ≫ z) v) :
    let U := fun a => s ⁻¹ᵁ V a
    let A := fun i j => V j ⊓ V i
    ∀ d : ∀ i j, pullback β (descendStageX z v (A i j)) ⟶ pullback β (descendStageX z v (A i j)),
      (∀ i j, d i j ≫ pullback.fst β _ = pullback.fst β _) →
      (∀ i, d i i ≫ descendStageV β z v (A i i) = descendStageV β z v (A i i)) →
      (∀ i j k, let H := A i j ⊓ A j k
                let χ := pullback.fst β (descendStageX z v H)
                let r := descendStageR β z v H
                let x := descendStageV β z v H
                ∃ y w, descendActionGraph β z v (A i j) (d i j) χ r x y ∧
                  descendActionGraph β z v (A j k) (d j k) χ r y w ∧
                  descendActionGraph β z v (A i k) (d i k) χ r x w) →
      ∃ t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme,
        (∀ i j, t i j ≫ (descendDouble p U j i).ι ≫ p = (descendDouble p U i j).ι ≫ p) ∧
        (∀ i, t i i = 𝟙 _) ∧ (∀ i j, t i j ≫ t j i = 𝟙 _) ∧
        (∀ {W : Scheme.{0}} (i j k : I)
          (a : W ⟶ (descendDouble p U i j).toScheme)
          (b : W ⟶ (descendDouble p U i k).toScheme)
          (c : W ⟶ (descendDouble p U j k).toScheme),
          a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι →
          c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι →
          c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι) ∧
        ∀ {W : Scheme.{0}} (i j : I) (a : W ⟶ (descendDouble p U i j).toScheme),
          let f := a ≫ (descendDouble p U i j).ι
          descendActionGraph β z v (A i j) (d i j) (f ≫ p ≫ u) (f ≫ p ≫ s) (f ≫ q)
            (a ≫ t i j ≫ (descendDouble p U j i).ι ≫ q) := by
  intro U A d hd diag triangle
  choose t overBase graph using fun i j => descendOpenAction β z v u s p q V h hp i j (d i j) (hd i j)
  have diagonal (i : I) : t i i = 𝟙 _ := by
    apply (cancel_mono (descendDouble p U i i).ι).mp
    rw [Category.id_comp]
    apply hp.hom_ext
    · rw [Category.assoc,overBase]
    · obtain ⟨g,_,_,hx,hy⟩ := graph i i (𝟙 _)
      rw [diag i, hx] at hy
      simp only [Category.id_comp] at hy
      rw [Category.assoc]
      exact hy.symm
  have law {W : Scheme.{0}} (i j k : I)
      (a : W ⟶ (descendDouble p U i j).toScheme)
      (b : W ⟶ (descendDouble p U i k).toScheme)
      (c : W ⟶ (descendDouble p U j k).toScheme)
      (hab : a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι)
      (hc : c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι) :
      c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι := by
    have he : (c ≫ (descendDouble p U j k).ι) ≫ p = (a ≫ (descendDouble p U i j).ι) ≫ p := by
      rw [hc,Category.assoc,Category.assoc,overBase,Category.assoc]
    apply hp.hom_ext
    · simp only [Category.assoc]
      rw [overBase j k,overBase i k,← Category.assoc,he,hab,Category.assoc]
    · have h₁ := graph i j a
      have h₂ := graph j k c
      have h₃ := graph i k b
      dsimp only at h₁ h₂ h₃
      rw [← hab] at h₃
      rw [← Category.assoc _ p u,← Category.assoc _ p s,he,Category.assoc _ p u,
        Category.assoc _ p s,hc,Category.assoc,Category.assoc] at h₂
      simp only [Category.assoc] at h₁ h₂ h₃ ⊢
      refine descendGraphCompose h₁ h₂ h₃ (by simp only [Category.assoc,h])
        (by simp only [Category.assoc,← hp.w,h]) ?_ (triangle i j k)
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨(a x).property.2,(a x).property.1⟩,?_,(a x).property.2⟩
      change ((a ≫ (descendDouble p U i j).ι) ≫ p ≫ s) x ∈ V k
      rw [hab]
      exact (b x).property.2
  refine ⟨t,overBase,diagonal,?_,fun i j k a b c => law i j k a b c,fun i j => graph i j⟩
  intro i j
  let b := P.homOfLE (show descendDouble p U i j ≤ descendDouble p U i i from
    le_inf inf_le_left inf_le_left)
  have hb : b ≫ (descendDouble p U i i).ι = (descendDouble p U i j).ι := by
    unfold b
    rw [Scheme.homOfLE_ι]
  have hl := law i j i (𝟙 _) b (t i j) (by rw [Category.id_comp,hb]) (by rw [Category.id_comp])
  rw [diagonal,Category.id_comp,hb] at hl
  apply (cancel_mono (descendDouble p U i j).ι).mp
  rw [Category.assoc,Category.id_comp]
  exact hl

#print axioms descendOpenLaw
end Q484.HeightFull
