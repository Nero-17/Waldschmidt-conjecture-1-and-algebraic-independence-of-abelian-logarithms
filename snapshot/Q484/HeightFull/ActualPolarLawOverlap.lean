import Q484.HeightFull.ActualVectorAtlasCorrection

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S X D T : Scheme.{0}} {U V : S.Opens} {R : Type} [CommRing R]

def polarShift (p : Input U V T) (z : R) : R :=
  match p with
  | .inl _ => 0
  | .inr _ => z

def ReadsShift (d : Γ((U ⊓ V : S.Opens).toScheme,⊤)) (φ : Γ(T,⊤) →+* R)
    (p : Input U V T) (z : R) : Prop :=
  ∀ x : T ⟶ (U ⊓ V : S.Opens).toScheme,
    x ≫ (U ⊓ V : S.Opens).ι = foot U V p → φ (x.appTop d) = z

theorem polarShiftDelta (d : Γ((U ⊓ V : S.Opens).toScheme,⊤)) (φ : Γ(T,⊤) →+* R)
    (p q : Input U V T) (z : R) (hz : ReadsShift d φ p z)
    (a : Γ(T,⊤)) (ha : transition U V d p q a) :
    φ a = polarShift q z - polarShift p z := by
  cases p <;> cases q
  · change a = 0 at ha
    rw [ha, map_zero, polarShift, polarShift, sub_self]
  · obtain ⟨x,hx,_,rfl⟩ := ha
    rw [hz x hx, polarShift, polarShift, sub_zero]
  · obtain ⟨x,_,hx,rfl⟩ := ha
    rw [map_neg, hz x hx, polarShift, polarShift, zero_sub]
  · change a = 0 at ha
    rw [ha, map_zero, polarShift, polarShift, sub_self]

variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}

theorem polarLawCorrects (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme)
    (p q : Input U V T) (out : Γ(T,⊤)) (ho : transition U V d p q out)
    (φ : Γ(T,⊤) →+* R) (inj : Function.Injective φ)
    (m i j k : R)
    (hi : ReadsShift d φ (restrictInput U V a c.first) i)
    (hj : ReadsShift d φ (restrictInput U V a c.secondInput) j)
    (hk : ReadsShift d φ p k)
    (hc : φ (a.appTop c.value) = -m + polarShift p k -
      polarShift (restrictInput U V a c.first) i - polarShift (restrictInput U V a c.secondInput) j)
    (he : φ (b.appTop e.value) = -m + polarShift q k -
      polarShift (restrictInput U V b e.first) i - polarShift (restrictInput U V b e.secondInput) j) :
    Corrects d c e a b out := by
  intro u v hu hv
  apply inj
  simp only [map_sub, hc, he, polarShiftDelta d φ _ _ i hi u hu,
    polarShiftDelta d φ _ _ j hj v hv, polarShiftDelta d φ _ _ k hk out ho]
  abel

#print axioms polarLawCorrects
end
end Q484.HeightFull.ActualVectorAtlas
