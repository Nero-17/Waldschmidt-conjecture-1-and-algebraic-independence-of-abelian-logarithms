import Q484.AddSection.Eval

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem vectorOpenSmoothRing {K R B : Type} [Field K] [CommRing R] [CommRing B]
    [Algebra K ℂ] [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B]
    (s w h : R) [IsLocalization.Away h B]
    (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤)
    (v : ℂ → B →ₐ[K] ℂ)
    (hs : AnalyticAt ℂ (fun z => v z (algebraMap R B s)) 0)
    (hw : AnalyticAt ℂ (fun z => v z (algebraMap R B w)) 0) :
    ∀ f, AnalyticAt ℂ (fun z => v z f) 0 := by
  have reg (a : R) : AnalyticAt ℂ (fun z => v z (algebraMap R B a)) 0 := by
    have ha : a ∈ Algebra.adjoin K ({s,w} : Set R) := by rw [gen]; exact Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hs
      · exact hw
    | algebraMap c =>
      simp only [← IsScalarTower.algebraMap_apply K R B,AlgHom.commutes]
      exact analyticAt_const
    | add x y _ _ ix iy =>
      simp only [map_add]
      exact ix.add iy
    | mul x y _ _ ix iy =>
      simp only [map_mul]
      exact ix.mul iy
  have unit : IsUnit (algebraMap R B h) :=
    IsLocalization.map_units B (⟨h,1,pow_one h⟩ : Submonoid.powers h)
  intro f
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj h f
  have eq : (fun z => v z f) = fun z => v z (algebraMap R B a) / v z (algebraMap R B h)^n := by
    funext z
    apply (eq_div_iff (pow_ne_zero n (unit.map (v z)).ne_zero)).mpr
    rw [← map_pow,← map_mul,ha]
  rw [eq]
  exact (reg a).div ((reg h).pow n) (pow_ne_zero n (unit.map (v 0)).ne_zero)

theorem vectorOpenSmooth {K R : Type} [Field K] [CommRing R] [Algebra K ℂ] [Algebra K R]
    (V : Over (Spec (.of K))) [Algebra R Γ(V.left, ⊤)] [IsScalarTower K R Γ(V.left, ⊤)]
    (s w h : R) [IsLocalization.Away h Γ(V.left, ⊤)]
    (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤)
    (y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ V))
    (hs : AnalyticAt ℂ (fun z => ev (y z) (algebraMap R Γ(V.left, ⊤) s)) 0)
    (hw : AnalyticAt ℂ (fun z => ev (y z) (algebraMap R Γ(V.left, ⊤) w)) 0) :
    ∀ f, AnalyticAt ℂ (fun z => ev (y z) f) 0 :=
  vectorOpenSmoothRing s w h gen (fun z => ev (y z)) hs hw

#print axioms vectorOpenSmooth
end Q484.HeightFull
