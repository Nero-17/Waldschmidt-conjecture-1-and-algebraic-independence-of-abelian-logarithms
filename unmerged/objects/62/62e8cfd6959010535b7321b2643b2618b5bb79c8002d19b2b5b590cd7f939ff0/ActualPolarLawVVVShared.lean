import Q484.HeightFull.ActualPolarLawParam
import Q484.HeightFull.ActualPolarLawVVVRead
open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {S D : Scheme.{0}} {U V : S.Opens}
variable {f g : D ⟶ S} {B : D.Opens}
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)
local notation "δ" => (Scheme.ΓSpecIso (.of ℂ)).hom

theorem polarLawVVVShared (patch : Correction U V (𝟙 S) f g B)
    (p q r : B.toScheme ⟶ V.toScheme)
    (hf : patch.first = .inr p) (hg : patch.secondInput = .inr q)
    (sum : D ⟶ S) (hr : r ≫ V.ι = B.ι ≫ sum)
    (s W : Γ(V.toScheme,⊤)) (l c : Γ(B.toScheme,⊤))
    (hl : p.appTop W = l*p.appTop s + c)
    (hl' : q.appTop W = l*q.appTop s + c)
    (law : ∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m i j k : ℂ),
      φ c*m = φ l → φ (p.appTop s)*i = 1 →
      φ (q.appTop s)*j = 1 → φ (r.appTop s)*k = 1 →
      φ patch.value = -m+k-i-j)
    (test : (Z₀ ⟶ D) → Prop) (m : (Z₀ ⟶ D) → ℂ)
    (h : ∀ v : Z₀ ⟶ D, test v → ∃ x y X Y : ℂ,
      x ≠ X ∧ y ≠ 0 ∧ Y ≠ 0 ∧ -x/y ≠ 0 ∧ -X/Y ≠ 0 ∧
      polarCoordinate (V:=V) s (v ≫ f) = -x/y ∧
      polarCoordinate (V:=V) s (v ≫ g) = -X/Y ∧
      polarCoordinate (V:=V) W (v ≫ f) = -1/y ∧
      polarCoordinate (V:=V) W (v ≫ g) = -1/Y ∧
      polarCoordinate (V:=V) s (v ≫ sum) ≠ 0 ∧ m v = (y-Y)/(x-X)) :
    ∀ w : Z₀ ⟶ B.toScheme, test (w ≫ B.ι) →
      δ (w.appTop patch.value) =
        -m (w ≫ B.ι) + polarShift (U:=U) (V:=V) (.inr r)
          (polarCoordinate (V:=V) s ((w ≫ B.ι) ≫ sum))⁻¹ -
        polarShift patch.first (polarCoordinate (V:=V) s (((w ≫ B.ι) ≫ f) ≫ 𝟙 S))⁻¹ -
        polarShift patch.secondInput (polarCoordinate (V:=V) s (((w ≫ B.ι) ≫ g) ≫ 𝟙 S))⁻¹ := by
  intro w hw
  obtain ⟨x,y,X,Y,ne,ny,nY,ni,nj,hi,hj,hw₁,hw₂,nz,hm⟩ := h _ hw
  have hp := patch.first_eq
  have hq := patch.second_eq
  rw [hf,foot,Category.comp_id] at hp
  rw [hg,foot,Category.comp_id] at hq
  have read (z : Γ(V.toScheme,⊤)) (t : B.toScheme ⟶ V.toScheme)
      (u : D ⟶ S) (ht : t ≫ V.ι = B.ι ≫ u) :
      δ (w.appTop (t.appTop z)) = polarCoordinate (V:=V) z ((w ≫ B.ι) ≫ u) := by
    refine (polarCoordinate_read z (w ≫ t)).trans ?_
    rw [Category.assoc,ht,Category.assoc]
  rw [Category.comp_id,Category.comp_id,hi,hj,hm]
  have v₁ := (read s p f hp).trans hi
  have v₂ := (read s q g hq).trans hj
  have t₁ := (read W p f hp).trans hw₁
  have t₂ := (read W q g hq).trans hw₂
  rw [hl,map_add,map_mul,map_add,map_mul,v₁] at t₁
  rw [hl',map_add,map_mul,map_add,map_mul,v₂] at t₂
  have res := polarLawVVVRead patch p q r hf hg s l c law w
    (Scheme.ΓSpecIso (.of ℂ)).hom.hom x y X Y _ ne ny nY
    v₁ v₂ (read s r sum hr) ni nj nz t₁.symm t₂.symm
  rw [hf,hg] at res ⊢
  exact res

#print axioms polarLawVVVShared
end Q484.HeightFull.ActualVectorAtlas
