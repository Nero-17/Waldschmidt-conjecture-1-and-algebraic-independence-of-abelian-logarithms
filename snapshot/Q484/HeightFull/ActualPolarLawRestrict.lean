import Q484.HeightFull.ActualVectorAtlasCorrection
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {S X D T E : Scheme.{0}} {U V : S.Opens}
    {d : Γ((U ⊓ V : S.Opens).toScheme,⊤)}

theorem polarTransitionPull {p q : Input U V E} {z : Γ(E,⊤)}
    (hz : transition U V d p q z) (r : T ⟶ E) {t : Γ(T,⊤)}
    (ht : transition U V d (restrictInput U V r p) (restrictInput U V r q) t) :
    t = r.appTop z := by
  cases p <;> cases q <;> simp only [transition, restrictInput] at hz ht
  · rw [hz,ht,map_zero]
  · obtain ⟨x,hx,_,rfl⟩ := hz
    obtain ⟨y,hy,_,rfl⟩ := ht
    have h : y = r ≫ x := by
      apply (cancel_mono (U ⊓ V : S.Opens).ι).mp
      rw [hy,Category.assoc,Category.assoc,hx]
    rw [h,Scheme.Hom.comp_appTop]
    rfl
  · obtain ⟨x,hx,_,rfl⟩ := hz
    obtain ⟨y,hy,_,rfl⟩ := ht
    have h : y = r ≫ x := by
      apply (cancel_mono (U ⊓ V : S.Opens).ι).mp
      rw [hy,Category.assoc,Category.assoc,hx]
    rw [h,map_neg,Scheme.Hom.comp_appTop]
    rfl
  · rw [hz,ht,map_zero]

theorem polarRestrictTwice (r : T ⟶ E) (a : E ⟶ D) (p : Input U V D) :
    restrictInput U V r (restrictInput U V a p) = restrictInput U V (r ≫ a) p := by
  cases p <;> simp only [restrictInput,Category.assoc]

theorem polarCorrectsPull {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}
    {c : Correction U V π f g B} {e : Correction U V π f g C}
    {a : E ⟶ B.toScheme} {b : E ⟶ C.toScheme} {out : Γ(E,⊤)}
    (hc : Corrects d c e a b out)
    (first : ∃ u, transition U V d (restrictInput U V a c.first) (restrictInput U V b e.first) u)
    (secondInput : ∃ v, transition U V d (restrictInput U V a c.secondInput)
      (restrictInput U V b e.secondInput) v) (r : T ⟶ E) :
    Corrects d c e (r ≫ a) (r ≫ b) (r.appTop out) := by
  obtain ⟨u,hu⟩ := first
  obtain ⟨v,hv⟩ := secondInput
  intro i j hi hj
  rw [← polarRestrictTwice,← polarRestrictTwice] at hi hj
  rw [polarTransitionPull hu r hi,polarTransitionPull hv r hj]
  have h := congrArg (fun z => r.appTop z) (hc u v hu hv)
  simp only [map_sub] at h
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop]
  exact h

#print axioms polarCorrectsPull
end
end Q484.HeightFull.ActualVectorAtlas
