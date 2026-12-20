import Q484.Crystal.KahlerRefine

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable (R : Type*) [CommRing R] (B C T V S : Type u)
  [CommRing B] [CommRing C] [CommRing T] [CommRing V] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra B S] [Algebra C S] [Algebra V S] [Algebra T S] [Algebra C V]
  [IsScalarTower R B S] [IsScalarTower R C S] [IsScalarTower R V S]
  [IsScalarTower R T S] [IsScalarTower R C V]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower C V S]
  (a b : C) (hab : IsCoprime a b)
  [IsLocalization.Away a T] [IsLocalization.Away b V]
  [IsLocalization.Away (a*b) S] [IsLocalization.Away (algebraMap C V a) S]
set_option maxHeartbeats 2400000
local notation "Ωm" => KaehlerDifferential.map R R

theorem transport_forms_comp (w : Ω[B⁄R]) :
    Ωm T S (Ωm B T w) = Ωm B S w := by
  have eq : ((Ωm T S).restrictScalars B).comp (Ωm B T) = Ωm B S := by
    ext x
    change Ωm T S (Ωm B T (D R B x)) = Ωm B S (D R B x)
    simp only [KaehlerDifferential.map_D,← IsScalarTower.algebraMap_apply]
  exact LinearMap.congr_fun eq w

noncomputable def transportRefine :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B V S) ⧸
      cechBoundaries (kahlerTotalD R B V S) _ (kahlerTotalSquare R B V S)) := by
  let u := (LinearMap.id : B →ₗ[R] B).prodMap (IsScalarTower.toAlgHom R C V).toLinearMap
  let v := ((LinearMap.id : Ω[B⁄R] →ₗ[R] Ω[B⁄R]).prodMap
    ((Ωm C V).restrictScalars R)).prodMap (IsScalarTower.toAlgHom R T S).toLinearMap
  let l := IsScalarTower.toAlgHom C T S
  let r := IsScalarTower.toAlgHom C V S
  refine cechH1LocalEquiv (kahlerTotalD R B C T) (kahlerTotalNext R B C T)
    (kahlerTotalD R B V S) (kahlerTotalNext R B V S) (kahlerTotalSquare R B C T)
    (kahlerTotalSquare R B V S) u v ((Ωm T S).restrictScalars R) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩
    change ((D R B x, Ωm C V (D R C y)), algebraMap T S (algebraMap B T x - algebraMap C T y)) =
      ((D R B x,D R V (algebraMap C V y)),algebraMap B S x-algebraMap V S (algebraMap C V y))
    rw [map_sub,KaehlerDifferential.map_D]
    simp only [← IsScalarTower.algebraMap_apply]
  · rintro ⟨⟨x,y⟩,z⟩
    change Ωm T S (Ωm B T x - Ωm C T y - D R T z) =
      Ωm B S x - Ωm V S (Ωm C V y) - D R S (algebraMap T S z)
    rw [map_sub,map_sub,KaehlerDifferential.map_D,transport_forms_comp R B T S,
      forms_square R C T V S]
  · rintro ⟨⟨x,y⟩,z⟩ hz
    obtain ⟨t,w,hw⟩ := cech_surjective a b hab l r z
    change algebraMap T S t - algebraMap V S w = z at hw
    change Ωm B S x - Ωm V S y - D R S z = 0 at hz
    rw [← hw,map_sub] at hz
    obtain ⟨c,⟨ct,cv⟩,_⟩ := kahler_local_cech R a b hab
      (Ωm B T x - D R T t) (y - D R V w) (D' := S) (by
        rw [map_sub,map_sub,KaehlerDifferential.map_D,KaehlerDifferential.map_D,
          transport_forms_comp R B T S]
        exact sub_eq_zero.mp (by convert hz using 1; abel))
    refine ⟨((x,c),t),(0,-w),?_,?_⟩
    · change Ωm B T x - Ωm C T c - D R T t = 0
      rw [ct]
      abel
    · change ((x-x,Ωm C V c-y),algebraMap T S t-z) =
        ((D R B 0,D R V (-w)),algebraMap B S 0-algebraMap V S (-w))
      rw [cv,← hw,map_zero,map_zero,map_neg,map_neg]
      simp only [Prod.mk.injEq]
      exact ⟨⟨by abel,by abel⟩,by abel⟩
  · rintro ⟨⟨x,y⟩,z⟩ ⟨s,t⟩ hz eq
    change Ωm B T x - Ωm C T y - D R T z = 0 at hz
    change ((x,Ωm C V y),algebraMap T S z) =
      ((D R B s,D R V t),algebraMap B S s-algebraMap V S t) at eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨⟨hx,hy⟩,he⟩ := eq
    obtain ⟨c,⟨ct,cv⟩,_⟩ := cech_glue a b hab l r (algebraMap B T s-z) t (by
      change algebraMap T S (algebraMap B T s-z) = algebraMap V S t
      rw [map_sub,← IsScalarTower.algebraMap_apply,he]
      abel)
    have cy : D R C c = y := by
      apply (kahler_local_cech R a b hab (D' := S) (Ωm C T y) (Ωm C V y)
        (forms_square R C T V S y)).unique
      · rw [KaehlerDifferential.map_D,KaehlerDifferential.map_D,ct,cv,map_sub,← hy,
          ← KaehlerDifferential.map_D R R B T s,← hx]
        exact ⟨sub_eq_zero.mp (by convert hz using 1; abel),rfl⟩
      · exact ⟨rfl,rfl⟩
    refine ⟨(s,c),?_⟩
    change ((D R B s,D R C c),algebraMap B T s-algebraMap C T c) = ((x,y),z)
    rw [cy,ct,← hx,sub_sub_cancel]

end Q484.Crystal


