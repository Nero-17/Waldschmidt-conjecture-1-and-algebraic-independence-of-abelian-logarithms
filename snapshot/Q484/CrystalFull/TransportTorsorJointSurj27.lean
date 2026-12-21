import Q484.CrystalFull.TransportIntegralMapsCharts

namespace Q484.Crystal.NeroFirstCopy
universe u
set_option maxHeartbeats 2600000
variable {O M : Type u} [CommRing O] [Field M] [Algebra O M]

theorem firstJointSurjPair27 {C : Type u} [CommRing C] [Algebra O C]
    (x y : M) (f : C →ₐ[O] Algebra.adjoin O ({x,y} : Set M))
    (a b : C) (ha : (f a : M) = x) (hb : (f b : M) = y) :
    Function.Surjective f := by
  let R := Algebra.adjoin O ({x,y} : Set M)
  have le : R ≤ (R.val.comp f).range := by
    apply Algebra.adjoin_le
    intro z hz
    rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
    · exact ⟨a,ha⟩
    · exact ⟨b,hb⟩
  intro z
  obtain ⟨c,hc⟩ := le z.property
  exact ⟨c,Subtype.ext hc⟩

theorem firstJointSurj27 (W : WeierstrassCurve.Affine O) (x y : M)
    (i : W.CoordinateRing →ₐ[O] M) (j : pdInfinityRing W →ₐ[O] M)
    (hx : i (traceFrobX W) = x) (hy : i (traceFrobY W) = y)
    (ht : j (traceFrobT W) = x/y) (hz : j (traceFrobZ W) = y⁻¹) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∃ (f : W.CoordinateRing →ₐ[O] R) (g : pdInfinityRing W →ₐ[O] S),
      Function.Surjective f ∧ Function.Surjective g ∧
      (∀ a, (f a : M) = i a) ∧ (∀ b, (g b : M) = j b) := by
  intro R S
  obtain ⟨f,hf⟩ := transport_integral_maps_affine W i R.val
    (fun _ _ h => Subtype.ext h)
    ⟨⟨x,Algebra.subset_adjoin (by simp)⟩,hx.symm⟩
    ⟨⟨y,Algebra.subset_adjoin (by simp)⟩,hy.symm⟩
  obtain ⟨g,hg⟩ := transport_integral_maps_infinity W j S.val
    (fun _ _ h => Subtype.ext h)
    ⟨⟨x/y,Algebra.subset_adjoin (by simp)⟩,ht.symm⟩
    ⟨⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩,hz.symm⟩
  exact ⟨f,g,firstJointSurjPair27 x y f (traceFrobX W) (traceFrobY W)
    ((hf _).trans hx) ((hf _).trans hy),
    firstJointSurjPair27 (x/y) y⁻¹ g (traceFrobT W) (traceFrobZ W)
    ((hg _).trans ht) ((hg _).trans hz),hf,hg⟩

#print axioms firstJointSurj27
end Q484.Crystal.NeroFirstCopy
