import Q484.HeightFull.ActualPolarLawRestrict
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S X D T : Scheme.{0}} {U V : S.Opens}
    {d : Γ((U ⊓ V : S.Opens).toScheme,⊤)}

theorem polarTransitionExists (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (p q : Input U V T) (h : foot U V p = foot U V q) :
    ∃ z, transition U V d p q z := by
  cases p <;> cases q <;> simp only [foot,transition] at h ⊢
  · exact ⟨0,rfl⟩
  · obtain ⟨x,hx,hy⟩ := both U V _ _ h
    exact ⟨_,x,hx,hy,rfl⟩
  · obtain ⟨x,hx,hy⟩ := both U V _ _ h.symm
    exact ⟨_,x,hx,hy,rfl⟩
  · exact ⟨0,rfl⟩

theorem polarCorrectsMeet {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}
    {c : Correction U V π f g B} {e : Correction U V π f g C}
    (l : (B ⊓ C : D.Opens).toScheme ⟶ B.toScheme)
    (r : (B ⊓ C : D.Opens).toScheme ⟶ C.toScheme)
    (hl : l ≫ B.ι = (B ⊓ C : D.Opens).ι) (hr : r ≫ C.ι = (B ⊓ C : D.Opens).ι)
    {p q : Input U V (B ⊓ C : D.Opens).toScheme} {z : Γ((B ⊓ C : D.Opens).toScheme,⊤)}
    (hz : transition U V d p q z) (hc : Corrects d c e l r z)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (h : a ≫ B.ι = b ≫ C.ι)
    (t : Γ(T,⊤))
    (ht : ∀ x : T ⟶ (B ⊓ C : D.Opens).toScheme, x ≫ l = a → x ≫ r = b →
      transition U V d (restrictInput U V x p) (restrictInput U V x q) t) :
    Corrects d c e a b t := by
  obtain ⟨x,hx,hy⟩ := both B C a b h
  have ha : x ≫ l = a := (cancel_mono B.ι).mp (by rw [Category.assoc,hl,hx])
  have hb : x ≫ r = b := (cancel_mono C.ι).mp (by rw [Category.assoc,hr,hy])
  have first := polarTransitionExists d (restrictInput U V l c.first)
      (restrictInput U V r e.first) (by
        simp only [represented_foot,c.first_eq,e.first_eq,
          ← Category.assoc,hl,hr])
  have secondInput := polarTransitionExists d (restrictInput U V l c.secondInput)
      (restrictInput U V r e.secondInput) (by
        simp only [represented_foot,c.second_eq,e.second_eq,
          ← Category.assoc,hl,hr])
  have H := polarCorrectsPull hc first secondInput x
  rw [ha,hb,← polarTransitionPull hz x (ht x ha hb)] at H
  exact H

#print axioms polarCorrectsMeet
end
end Q484.HeightFull.ActualVectorAtlas
