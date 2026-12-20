import Q484.HeightFull.N7LocalInputActual

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
theorem n7DifferenceBoundary {L R S T : Type} [Field L] [CommRing R] [CommRing S] [CommRing T]
    (l : S →+* R) (r : T →+* R) (φ : L →+* R)
    (left : ∀ c, ∃ u, l u = φ c) (right : ∀ c, ∃ u, r u = φ c)
    (z : R) (span : ∀ q : R, ∃ c : L, ∃ h k, l h - r k = q - z * φ c) :
    ∃ δ : R →+ L, (∀ q, δ q = 0 ↔ ∃ h k, l h - r k = q) ∧
      ∀ q c, δ (q * φ c) = δ q * c := by
  let D : R → Prop := fun q => ∃ h k, l h - r k = q
  have add {x y : R} (hx : D x) (hy : D y) : D (x+y) := by
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by rw [map_add,map_add]; ring⟩
  have sub {x y : R} (hx : D x) (hy : D y) : D (x-y) := by
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a-c,b-d,by rw [map_sub,map_sub]; ring⟩
  have mul {x : R} (hx : D x) (c : L) : D (x * φ c) := by
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨u,hu⟩ := left c
    obtain ⟨w,hw⟩ := right c
    exact ⟨a*u,b*w,by rw [map_mul,map_mul,hu,hw,sub_mul]⟩
  by_cases hz : D z
  · refine ⟨0,fun q => ?_,fun q c => by simp⟩
    obtain ⟨c,hc⟩ := span q
    have h := add (x:=q-z*φ c) hc (mul hz c)
    rw [sub_add_cancel] at h
    exact ⟨fun _ => h,fun _ => rfl⟩
  have unique (q : R) (a b : L) (ha : D (q-z*φ a)) (hb : D (q-z*φ b)) : a = b := by
    by_contra ne
    have h := sub hb ha
    rw [show q-z*φ b-(q-z*φ a) = z*φ (a-b) by rw [map_sub]; ring] at h
    have h' := mul h (a-b)⁻¹
    rw [mul_assoc,← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ne),map_one,mul_one] at h'
    exact hz h'
  choose c hc using span
  have zero : D 0 := ⟨0,0,by simp⟩
  have c0 : c 0 = 0 := unique 0 _ _ (hc 0) (by simpa using zero)
  have cadd (x y : R) : c (x+y) = c x + c y := by
    apply unique (x+y) _ _ (hc _)
    rw [map_add,mul_add,show x+y-(z*φ (c x)+z*φ (c y)) = (x-z*φ (c x))+(y-z*φ (c y)) by ring]
    exact add (hc x) (hc y)
  let δ : R →+ L := { toFun := c, map_zero' := c0, map_add' := cadd }
  refine ⟨δ,fun q => ?_,fun q a => ?_⟩
  · change c q = 0 ↔ D q
    constructor
    · intro h
      have hq : D (q-z*φ (c q)) := hc q
      simpa only [h,map_zero,mul_zero,sub_zero] using hq
    · intro h
      exact unique q _ _ (hc q) (by simpa using h)
  · change c (q*φ a) = c q * a
    apply unique _ _ _ (hc _)
    rw [map_mul,← mul_assoc,← sub_mul]
    exact mul (hc q) a

#print axioms n7DifferenceBoundary
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

theorem n7LocalBoundarySource (U V : A.variety.left.Opens) (cov : U ⊔ V = ⊤)
    (sections : ∀ F : VectorExtension A,
      ∃ (s : bostBaseOpen A.variety U ⟶ F.total) (t : bostBaseOpen A.variety V ⟶ F.total),
        s ≫ F.projection = bostBaseOpenMap A.variety U ∧
        t ≫ F.projection = bostBaseOpenMap A.variety V)
    (span :
      let P := (p₀).left ⁻¹ᵁ U
      let Q := (p₀).left ⁻¹ᵁ V
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      ∃ z : Γ(W.left,⊤), ∀ q : Γ(W.left,⊤), ∃ c : L₀, ∃ h k,
        a.left.appTop h - b.left.appTop k =
          q - z * σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) :
    N7AtlasLocalInput A := by
  refine n7LocalInputActual U V cov sections ?_
  intro P Q a b W σ
  obtain ⟨z,hz⟩ := span
  let φ := ((Scheme.ΓSpecIso (.of L₀)).inv ≫ σ.left.appTop).hom
  have base : a ≫ bostBaseOpenMap X₀ P = b ≫ bostBaseOpenMap X₀ Q :=
    Over.OverMorphism.ext (isPullback_opens_inf P Q).w
  have alt : σ = b ≫ bostBaseOpenMap X₀ Q ≫ actualArrowSecond L₀ A.variety := by
    unfold σ
    rw [← Category.assoc,base,Category.assoc]
  refine n7DifferenceBoundary a.left.appTop.hom b.left.appTop.hom φ ?_ ?_ z hz
  · intro c
    refine ⟨(bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety).left.appTop
      ((Scheme.ΓSpecIso (.of L₀)).inv c),?_⟩
    change _ = (a.left ≫ (bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety).left).appTop
      ((Scheme.ΓSpecIso (.of L₀)).inv c)
    rw [Scheme.Hom.comp_appTop]
    rfl
  · intro c
    refine ⟨(bostBaseOpenMap X₀ Q ≫ actualArrowSecond L₀ A.variety).left.appTop
      ((Scheme.ΓSpecIso (.of L₀)).inv c),?_⟩
    change _ = σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)
    rw [alt]
    change _ = (b.left ≫ (bostBaseOpenMap X₀ Q ≫ actualArrowSecond L₀ A.variety).left).appTop
      ((Scheme.ΓSpecIso (.of L₀)).inv c)
    rw [Scheme.Hom.comp_appTop]
    rfl

#print axioms n7LocalBoundarySource
end Q484.HeightFull
