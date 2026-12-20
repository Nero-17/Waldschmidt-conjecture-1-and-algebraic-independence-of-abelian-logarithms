import Q484.HeightFull.ActualVectorAtlasGroupInverse

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S X : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

theorem inverseOnCover (d : Γ((I₀).toScheme,⊤)) (π : X ⟶ S)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (n : S ⟶ S) (nu : U.toScheme ⟶ U.toScheme) (nv : V.toScheme ⟶ V.toScheme)
    (ni : (I₀).toScheme ⟶ (I₀).toScheme)
    (hu : nu ≫ U.ι = U.ι ≫ n) (hv : nv ≫ V.ι = V.ι ≫ n)
    (hn : ni ≫ (I₀).ι = (I₀).ι ≫ n) (hnn : n ≫ n = 𝟙 S)
    (hd : ni.appTop d = -d)
    (hcover : U ⊔ V = ⊤) :
    let B := π ⁻¹ᵁ U
    let C := π ⁻¹ᵁ V
    ∃ (p : B.toScheme ⟶ U.toScheme) (q : C.toScheme ⟶ V.toScheme),
      p ≫ U.ι = B.ι ≫ π ∧ q ≫ V.ι = C.ι ≫ π ∧
    ∃ (r : X ⟶ X) (z : Γ(B.toScheme,⊤)) (w : Γ(C.toScheme,⊤)),
      r ≫ π = π ≫ n ∧
      (∀ {T : Scheme.{0}} (a : T ⟶ B.toScheme),
        homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) ≫ i = a ≫ B.ι) ∧
      (∀ {T : Scheme.{0}} (a : T ⟶ C.toScheme),
        homOfVector (a ≫ q) (fun _ : Unit => a.appTop w) ≫ j = a ≫ C.ι) ∧
      B.ι ≫ r = homOfVector (p ≫ nu) (fun _ : Unit => -z) ≫ i ∧
      C.ι ≫ r = homOfVector (q ≫ nv) (fun _ : Unit => -w) ≫ j := by
  intro B C
  let p := IsOpenImmersion.lift U.ι (B.ι ≫ π)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  let q := IsOpenImmersion.lift V.ι (C.ι ≫ π)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  have hp : p ≫ U.ι = B.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have hq : q ≫ V.ι = C.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have cv : iSup (Sum.elim (fun _ : Unit => B) (fun _ : Unit => C)) = ⊤ := by
    apply top_unique
    intro x _
    have hx : π x ∈ U ⊔ V := by rw [hcover]; trivial
    apply TopologicalSpace.Opens.mem_iSup.mpr
    rcases hx with h|h
    · exact ⟨.inl (),h⟩
    · exact ⟨.inr (),h⟩
  exact ⟨p,q,hp,hq,inverseOnCharts U V d π i j hi hj glue n nu nv ni hu hv hn hnn hd
    B C cv p q hp hq⟩

#print axioms inverseOnCover
end
end Q484.HeightFull.ActualVectorAtlas
