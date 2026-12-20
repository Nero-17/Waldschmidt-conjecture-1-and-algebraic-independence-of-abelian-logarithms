import Q484.HeightFull.DescendOpenFirst


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P S : Scheme.{0}} (p : P ⟶ S) {J : Type} (U : J → S.Opens)

abbrev descendPatch (i : J) := p ⁻¹ᵁ U i
abbrev descendDouble (i j : J) : P.Opens := descendPatch p U i ⊓ descendPatch p U j

variable (t : ∀ i j, (descendDouble p U i j).toScheme ⟶ (descendDouble p U j i).toScheme)
  (overBase : ∀ i j, t i j ≫ (descendDouble p U j i).ι ≫ p =
    (descendDouble p U i j).ι ≫ p)
  (diagonal : ∀ i, t i i = 𝟙 _)
  (inverse : ∀ i j, t i j ≫ t j i = 𝟙 _)
  (law : ∀ {W : Scheme.{0}} (i j k : J)
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (c : W ⟶ (descendDouble p U j k).toScheme),
    a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι →
    c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι →
    c ≫ t j k ≫ (descendDouble p U k j).ι = b ≫ t i k ≫ (descendDouble p U k i).ι)

include overBase in
theorem descendTripleLift {W : Scheme.{0}} (i j k : J)
    (a : W ⟶ (descendDouble p U i j).toScheme)
    (b : W ⟶ (descendDouble p U i k).toScheme)
    (h : a ≫ (descendDouble p U i j).ι = b ≫ (descendDouble p U i k).ι) :
    ∃ c : W ⟶ (descendDouble p U j k).toScheme,
      c ≫ (descendDouble p U j k).ι = a ≫ t i j ≫ (descendDouble p U j i).ι := by
  have hr : Set.range (a ≫ t i j ≫ (descendDouble p U j i).ι) ⊆
      Set.range (descendDouble p U j k).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    refine ⟨((t i j) (a x)).property.1,?_⟩
    have he : (a ≫ t i j ≫ (descendDouble p U j i).ι) ≫ p =
        (b ≫ (descendDouble p U i k).ι) ≫ p := by
      rw [Category.assoc,Category.assoc,overBase,← Category.assoc,h]
    change ((a ≫ t i j ≫ (descendDouble p U j i).ι) ≫ p) x ∈ U k
    rw [he]
    exact (b x).property.2
  exact ⟨IsOpenImmersion.lift _ _ hr,IsOpenImmersion.lift_fac _ _ _⟩

def descendProductAtlas : PicGeoGlueAtlas J where
  U i := (descendPatch p U i).toScheme
  V i j := (descendDouble p U i j).toScheme
  f i j := descendOpenFirstMap (descendPatch p U i) (descendPatch p U j)
  f_open i j := by unfold descendOpenFirstMap; infer_instance
  f_id i := descendOpenFirst _
  t := t
  t_id := diagonal
  t_inv := inverse
  compose := by
    intro W i j k a b h
    have he := congrArg (fun z => z ≫ (descendPatch p U i).ι) h
    simp only [Category.assoc,descendOpenFirstMap_ι] at he
    obtain ⟨c,hc⟩ := descendTripleLift p U t overBase i j k a b he
    refine ⟨c,?_,?_⟩
    · rw [← cancel_mono (descendPatch p U j).ι]
      simp only [Category.assoc,descendOpenFirstMap_ι]
      exact hc
    · rw [← cancel_mono (descendPatch p U k).ι]
      simp only [Category.assoc,descendOpenFirstMap_ι]
      exact law i j k a b c he hc

end
end Q484.HeightFull

