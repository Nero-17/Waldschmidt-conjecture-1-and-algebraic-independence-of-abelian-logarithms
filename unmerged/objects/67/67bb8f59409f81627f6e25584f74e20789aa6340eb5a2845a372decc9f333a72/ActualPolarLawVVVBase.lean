import Q484.HeightFull.ActualPolarLawVVVCombined
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj
open CartesianMonoidalCategory
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "N₀" => ((fst C.variety C.variety * snd C.variety C.variety)⁻¹).left
local notation "V" => actionPolarOpen e b
local notation "Ω" => ((F₁ ⁻¹ᵁ (V) ⊓ F₂ ⁻¹ᵁ (V) ⊓ N₀ ⁻¹ᵁ (V)) : (pullback σ σ).Opens)

theorem actualPolarLawVVVBase (a₄ : K) :
    let X := (Ω).toScheme
    let base := (Ω).ι
    let Y : Over (Spec (.of K)) := Over.mk (base ≫ F₁ ≫ σ)
    ∃ (F G H : X ⟶ (V).toScheme) (A₀ B₀ : Γ(X,⊤)),
      F ≫ (V).ι = base ≫ F₁ ∧ G ≫ (V).ι = base ≫ F₂ ∧
      H ≫ (V).ι = base ≫ N₀ ∧
      ∀ {T : Over (Spec (.of K))} (m : T ⟶ Y) (i : Over.mk (fieldSpecMap K ℂ) ⟶ T),
        ev i (m.left.appTop A₀) = algebraMap K ℂ a₄ ∧
        ev i (m.left.appTop B₀) = algebraMap K ℂ b := by
  intro X base Y
  have lift (r : pullback σ σ ⟶ C.variety.left) (hr : (Ω) ≤ r ⁻¹ᵁ (V)) :
      ∃ f : X ⟶ (V).toScheme, f ≫ (V).ι = base ≫ r := by
    have h : Set.range (base ≫ r) ⊆ Set.range (V).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact hr (show base x ∈ (Ω) from x.property)
    exact ⟨IsOpenImmersion.lift (V).ι _ h,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨F,hF⟩ := lift F₁ (le_trans inf_le_left inf_le_left)
  obtain ⟨G,hG⟩ := lift F₂ (le_trans inf_le_left inf_le_right)
  obtain ⟨H,hH⟩ := lift N₀ inf_le_right
  let c : K → Γ(X,⊤) := fun k => Y.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv k)
  refine ⟨F,G,H,c a₄,c b,hF,hG,hH,?_⟩
  intro T m i
  have hconst (k : K) :
      ev i (m.left.appTop (c k)) = algebraMap K ℂ k := by
    refine Eq.trans ?_ ((ev i).commutes k)
    apply congrArg (fun z => ev i z)
    have happ : T.hom.appLE ⊤ ⊤ (show ⊤ ≤ T.hom ⁻¹ᵁ ⊤ from le_rfl) =
        T.hom.appTop := Scheme.Hom.appLE_eq_app T.hom (U := ⊤)
    change (m.left ≫ Y.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) =
      T.hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k)
    erw [happ]
    rw [Over.w]
  exact ⟨hconst a₄, hconst b⟩

#print axioms actualPolarLawVVVBase
end Q484.HeightFull
