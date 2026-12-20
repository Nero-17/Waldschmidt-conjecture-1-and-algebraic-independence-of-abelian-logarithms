import Q484.HeightFull.ActualPolarLawOpenMeet
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
attribute [local instance] sectionAlgebra
variable {S X D : Scheme.{0}} {U V : S.Opens}
variable {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}
set_option maxHeartbeats 2500000
local notation "M₀" => (B ⊓ C : D.Opens)
set_option quotPrecheck false
local notation "Z₀" => Spec (.of ℂ)

theorem polarLawShared {K : Type} [Field K] [Algebra K ℂ]
    (base : (M₀).toScheme ⟶ Spec (.of K)) [IsReduced (Over.mk base).left]
    (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (r : (U ⊓ V : S.Opens).toScheme ⟶ V.toScheme)
    (hr : r ≫ V.ι = (U ⊓ V : S.Opens).ι)
    (s : Γ(V.toScheme,⊤)) (hd : d * r.appTop s = 1)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : (M₀).toScheme ⟶ B.toScheme) (b : (M₀).toScheme ⟶ C.toScheme)
    (ha : a ≫ B.ι = (M₀).ι) (hb : b ≫ C.ι = (M₀).ι)
    (p : Input U V B.toScheme) (q : Input U V C.toScheme)
    (sum : D ⟶ S) (hp : foot U V p = B.ι ≫ sum) (hq : foot U V q = C.ι ≫ sum)
    (test : (Z₀ ⟶ D) → Prop)
    (hn : ComplexTest (fun w : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk base => test (w.left ≫ (M₀).ι)))
    (m : (Z₀ ⟶ D) → ℂ) (param : (Z₀ ⟶ S) → ℂ)
    (read : ∀ x : Z₀ ⟶ V.toScheme,
      (Scheme.ΓSpecIso (.of ℂ)).hom (x.appTop s) = param (x ≫ V.ι))
    (law₁ :       ∀ w : Z₀ ⟶ B.toScheme, test (w ≫ B.ι) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop c.value) =
        -m (w ≫ B.ι) + polarShift p (param ((w ≫ B.ι) ≫ sum))⁻¹ -
        polarShift c.first (param (((w ≫ B.ι) ≫ f) ≫ π))⁻¹ -
        polarShift c.secondInput (param (((w ≫ B.ι) ≫ g) ≫ π))⁻¹)
    (law₂ :       ∀ w : Z₀ ⟶ C.toScheme, test (w ≫ C.ι) →
      (Scheme.ΓSpecIso (.of ℂ)).hom (w.appTop e.value) =
        -m (w ≫ C.ι) + polarShift q (param ((w ≫ C.ι) ≫ sum))⁻¹ -
        polarShift e.first (param (((w ≫ C.ι) ≫ f) ≫ π))⁻¹ -
        polarShift e.secondInput (param (((w ≫ C.ι) ≫ g) ≫ π))⁻¹) :
    ∀ {T : Scheme.{0}} (A : T ⟶ B.toScheme) (E : T ⟶ C.toScheme),
      A ≫ B.ι = E ≫ C.ι → ∀ t : Γ(T,⊤),
      transition U V d (restrictInput U V A p) (restrictInput U V E q) t →
      Corrects d c e A E t := by
  have same : foot U V (restrictInput U V a p) = foot U V (restrictInput U V b q) := by
    simp only [represented_foot,hp,hq,← Category.assoc,ha,hb]
  have shift {T R : Scheme.{0}} (i : T ⟶ R) (z : Input U V R) (v : ℂ) :
      polarShift (restrictInput U V i z) v = polarShift z v := by cases z <;> rfl
  intro T A E h t ht
  refine polarLawOpenMeet base d r hr s hd c e a b _ _ same ha hb _ hn ?_ A E h t ?_
  · intro w hw
    let y := w.left ≫ (M₀).ι
    refine ⟨m y,param ((y ≫ f) ≫ π),param ((y ≫ g) ≫ π),param (y ≫ sum),?_,?_,?_,?_,?_⟩
    · intro x hx
      change (Scheme.ΓSpecIso (.of ℂ)).hom ((w.left ≫ x).appTop s) = _
      refine (read (w.left ≫ x)).trans ?_
      rw [Category.assoc,hx,represented_foot,c.first_eq,← Category.assoc a,← Category.assoc a,ha]; simp only [y,Category.assoc]
    · intro x hx
      change (Scheme.ΓSpecIso (.of ℂ)).hom ((w.left ≫ x).appTop s) = _
      refine (read (w.left ≫ x)).trans ?_
      rw [Category.assoc,hx,represented_foot,c.second_eq,← Category.assoc a,← Category.assoc a,ha]; simp only [y,Category.assoc]
    · intro x hx
      change (Scheme.ΓSpecIso (.of ℂ)).hom ((w.left ≫ x).appTop s) = _
      refine (read (w.left ≫ x)).trans ?_
      rw [Category.assoc,hx,represented_foot,hp,← Category.assoc a,ha]; simp only [y,Category.assoc]
    · have h₁ := law₁ (w.left ≫ a)
        (by rw [Category.assoc,ha]; exact hw)
      rw [Category.assoc w.left a B.ι,ha] at h₁
      simp only [shift]
      exact h₁
    · have h₂ := law₂ (w.left ≫ b)
        (by rw [Category.assoc,hb]; exact hw)
      rw [Category.assoc w.left b C.ι,hb] at h₂
      simp only [shift]
      exact h₂
  · intro x hx hy
    rw [polarRestrictTwice,polarRestrictTwice,hx,hy]
    exact ht

#print axioms polarLawShared
end Q484.HeightFull.ActualVectorAtlas



