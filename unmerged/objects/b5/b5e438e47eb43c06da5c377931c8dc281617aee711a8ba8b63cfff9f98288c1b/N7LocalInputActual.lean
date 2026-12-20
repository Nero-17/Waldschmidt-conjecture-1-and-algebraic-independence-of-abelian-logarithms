import Q484.HeightFull.N7AtlasLocalSpan

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

theorem n7LocalInputActual (U V : A.variety.left.Opens) (cov : U ⊔ V = ⊤)
    (sections : ∀ F : VectorExtension A,
      ∃ (s : bostBaseOpen A.variety U ⟶ F.total) (t : bostBaseOpen A.variety V ⟶ F.total),
        s ≫ F.projection = bostBaseOpenMap A.variety U ∧
        t ≫ F.projection = bostBaseOpenMap A.variety V)
    (residue :
      let P := (p₀).left ⁻¹ᵁ U
      let Q := (p₀).left ⁻¹ᵁ V
      let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
      let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
      let W := bostBaseOpen X₀ (P ⊓ Q)
      let σ := a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety
      ∃ δ : Γ(W.left,⊤) →+ L₀,
        (∀ q, δ q = 0 ↔ ∃ h k, a.left.appTop h - b.left.appTop k = q) ∧
        ∀ z c, δ (z * σ.left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) = δ z * c) :
    N7AtlasLocalInput A := by
  let P := (p₀).left ⁻¹ᵁ U
  let Q := (p₀).left ⁻¹ᵁ V
  let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
  let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
  let W := bostBaseOpen X₀ (P ⊓ Q)
  obtain ⟨δ,ker,scale⟩ := residue
  choose s t hs ht using sections
  have transitions (E : VectorExtension A) (hd : E.degree = 1) :
      ∃ z : Γ(W.left,⊤),
        a ≫ (bostBaseRestrict X₀ p₀ U ≫ s E) =
          (b ≫ (bostBaseRestrict X₀ p₀ V ≫ t E)) * (E.kernel W (fun _ => z)).toMul := by
    obtain ⟨z,hz,_⟩ := actualBostSectionOpen E L₀ U V cov (s E) (t E) (hs E) (ht E) hd
    exact ⟨z,hz⟩
  let coord : VectorExtension A → L₀ := fun E =>
    if hd : E.degree = 1 then δ (transitions E hd).choose else 0
  let v : ∀ E : VectorExtension A, L₀ →ₗ[L₀] L₀ :=
    fun E => coord E • LinearMap.id
  refine ⟨L₀,inferInstance,inferInstance,inferInstance,Module.finrank_self L₀,v,?_⟩
  intro E hd
  refine ⟨U,V,cov,s E,t E,hs E,ht E,?_⟩
  intro P' Q' a' b' W' x y D r g σ
  refine ⟨(transitions E hd).choose,δ,(transitions E hd).choose_spec,
    fun q => (ker q).mp,fun h k => (ker _).mpr ⟨h,k,rfl⟩,?_,?_⟩
  · intro c
    change δ ((transitions E hd).choose *
      (a ≫ bostBaseOpenMap X₀ P ≫ actualArrowSecond L₀ A.variety).left.appTop
        ((Scheme.ΓSpecIso (.of L₀)).inv c)) = coord E * c
    rw [scale]
    simp only [coord,dif_pos hd]
  intro F
  let u : ∀ j, D j ⟶ F.total := fun j => by
    cases j
    · exact bostBaseRestrict X₀ p₀ U ≫ s F
    · exact bostBaseRestrict X₀ p₀ V ≫ t F
  refine ⟨u,?_⟩
  intro j
  cases j
  · change (bostBaseRestrict X₀ p₀ U ≫ s F) ≫ F.projection =
      (bostBaseRestrict X₀ p₀ U ≫ s E) ≫ E.projection
    rw [Category.assoc,Category.assoc,hs F,hs E]
  · change (bostBaseRestrict X₀ p₀ V ≫ t F) ≫ F.projection =
      (bostBaseRestrict X₀ p₀ V ≫ t E) ≫ E.projection
    rw [Category.assoc,Category.assoc,ht F,ht E]

#print axioms n7LocalInputActual
end Q484.HeightFull
