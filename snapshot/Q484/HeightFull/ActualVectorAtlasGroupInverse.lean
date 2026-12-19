import Q484.HeightFull.ActualVectorAtlasLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S X : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

theorem inverseOnCharts (d : Γ((I₀).toScheme,⊤)) (π : X ⟶ S)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (n : S ⟶ S) (nu : U.toScheme ⟶ U.toScheme) (nv : V.toScheme ⟶ V.toScheme)
    (ni : (I₀).toScheme ⟶ (I₀).toScheme)
    (hu : nu ≫ U.ι = U.ι ≫ n) (hv : nv ≫ V.ι = V.ι ≫ n)
    (hn : ni ≫ (I₀).ι = (I₀).ι ≫ n) (hnn : n ≫ n = 𝟙 S)
    (hd : ni.appTop d = -d)
    (B C : X.Opens) (cover : iSup (Sum.elim (fun _ : Unit => B) (fun _ : Unit => C)) = ⊤)
    (p : B.toScheme ⟶ U.toScheme) (q : C.toScheme ⟶ V.toScheme)
    (hp : p ≫ U.ι = B.ι ≫ π) (hq : q ≫ V.ι = C.ι ≫ π) :
    ∃ (r : X ⟶ X) (z : Γ(B.toScheme,⊤)) (w : Γ(C.toScheme,⊤)),
      r ≫ π = π ≫ n ∧
      (∀ {T : Scheme.{0}} (a : T ⟶ B.toScheme),
        homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) ≫ i = a ≫ B.ι) ∧
      (∀ {T : Scheme.{0}} (a : T ⟶ C.toScheme),
        homOfVector (a ≫ q) (fun _ : Unit => a.appTop w) ≫ j = a ≫ C.ι) ∧
      B.ι ≫ r = homOfVector (p ≫ nu) (fun _ : Unit => -z) ≫ i ∧
      C.ι ≫ r = homOfVector (q ≫ nv) (fun _ : Unit => -w) ≫ j := by
  obtain ⟨z,hz⟩ := readChart U π i hi p B.ι hp
  obtain ⟨w,hw⟩ := readChart V π j hj q C.ι hq
  have mix (T : Scheme.{0}) (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme)
      (h : a ≫ B.ι = b ≫ C.ι) (x : T ⟶ (I₀).toScheme)
      (hx : x ≫ (I₀).ι = (a ≫ p ≫ nu) ≫ U.ι) :
      b.appTop (-w) = a.appTop (-z) + x.appTop d := by
    have h₁ : (x ≫ ni) ≫ (I₀).ι = (a ≫ p) ≫ U.ι := by
      rw [Category.assoc,hn,← Category.assoc,hx]
      simp only [Category.assoc,hu,hnn,Category.comp_id]
    have h₂ : (x ≫ ni) ≫ (I₀).ι = (b ≫ q) ≫ V.ι := by
      rw [h₁,Category.assoc,hp,← Category.assoc,h,Category.assoc,Category.assoc,hq]
    have he : homOfVector (b ≫ q) (fun _ : Unit => b.appTop w) =
        homOfVector (b ≫ q) (fun _ : Unit => a.appTop z + (x ≫ ni).appTop d) := by
      apply hj.hom_ext
      · rw [homOfVector_over,homOfVector_over]
      · rw [hw,← changeChart U V d i j glue (x ≫ ni) _ _ h₁ h₂,hz,h]
    have e := congrArg (fun g : T ⟶ 𝔸(Unit; V.toScheme) => g.appTop (coord V.toScheme ())) he
    have eq : b.appTop w = a.appTop z + (x ≫ ni).appTop d := by
      simpa only [homOfVector_appTop_coord] using e
    rw [map_neg,map_neg,eq,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hd,map_neg]
    abel
  obtain ⟨r,hr,hr₁,hr₂⟩ := glueLaw U V d π i j hi hj glue (π ≫ n)
    (fun _ : Unit => B) (fun _ : Unit => C) cover (fun _ => p ≫ nu) (fun _ => q ≫ nv)
    (fun _ => by rw [Category.assoc,hu,← Category.assoc,hp,Category.assoc])
    (fun _ => by rw [Category.assoc,hv,← Category.assoc,hq,Category.assoc])
    (fun _ => -z) (fun _ => -w)
    (fun _ _ _ a b h => by rw [(cancel_mono B.ι).mp h])
    (fun _ _ _ a b h => by rw [(cancel_mono C.ι).mp h])
    (fun _ _ => mix)
  exact ⟨r,z,w,hr,hz,hw,hr₁ (),hr₂ ()⟩

#print axioms inverseOnCharts
end
end Q484.HeightFull.ActualVectorAtlas
