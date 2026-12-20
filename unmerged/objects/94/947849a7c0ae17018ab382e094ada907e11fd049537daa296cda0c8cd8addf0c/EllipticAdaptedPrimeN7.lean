import Q484.Geometry.ChartExistence
import Q484.Rank.BostDimension

namespace Q484.Unnumbered
open Q484.Geometry AlgebraicGeometry Module
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A : AbelianVariety K}

theorem elliptic_adapted_parameters (E : VectorExtension A)
    (dim : finrank K (lieSpace E.total E.origin) = 2)
    (D : A.parameters (Fin 1)) (hd : A.goodParameters D) :
    ∃ (B : E.parameters (Fin 2)) (h : B.U ≤ E.projection.left ⁻¹ᵁ D.U),
      E.goodParameters B ∧
      B.coord 0 = E.projection.left.appLE D.U B.U h (D.coord 0) := by
  obtain ⟨n,C,j,h,hc,hj⟩ := E.adapted_chart D hd
  let F : lieSpace E.total E.origin →ₗ[K] (Fin n → K) :=
    LinearMap.pi (fun i => germDifferential E.total E.origin (C.germ i))
  have hn : n = 2 := by
    have he := (LinearEquiv.ofBijective F hc.2).finrank_eq
    rw [dim, Module.finrank_pi, Fintype.card_fin] at he
    exact he.symm
  subst n
  let e := Equiv.swap (0 : Fin 2) (j 0)
  let B : E.parameters (Fin 2) := ⟨C.U,C.he,fun i => C.coord (e i)⟩
  refine ⟨B,h,⟨fun i => hc.1 (e i), ?_⟩, ?_⟩
  · constructor
    · intro x y hxy
      apply hc.2.1
      funext i
      have hi : Lie.eval E.total E.origin x (C.germ (e (e.symm i))) =
          Lie.eval E.total E.origin y (C.germ (e (e.symm i))) := congrFun hxy (e.symm i)
      rwa [e.apply_symm_apply] at hi
    · intro y
      obtain ⟨x,hx⟩ := hc.2.2 (fun i => y (e.symm i))
      refine ⟨x, ?_⟩
      funext i
      exact (congrFun hx (e i)).trans (congrArg y (e.symm_apply_apply i))
  · change C.coord (Equiv.swap (0 : Fin 2) (j 0) 0) = _
    rw [Equiv.swap_apply_left]
    exact hj 0

theorem elliptic_universal_parameters (E : VectorExtension A) (hu : E.universal)
    (degree : Q484.Rank.BostDimension A)
    (dim : finrank K (lieSpace A.variety A.origin) = 1) :
    ∃ (D : A.parameters (Fin 1)) (B : E.parameters (Fin 2))
      (h : B.U ≤ E.projection.left ⁻¹ᵁ D.U), A.goodParameters D ∧ E.goodParameters B ∧
      B.coord 0 = E.projection.left.appLE D.U B.U h (D.coord 0) := by
  obtain ⟨n,D,hd⟩ := A.exists_goodParameters
  let F : lieSpace A.variety A.origin →ₗ[K] (Fin n → K) :=
    LinearMap.pi (fun i => germDifferential A.variety A.origin (D.germ i))
  have hn : n = 1 := by
    have he := (LinearEquiv.ofBijective F hd.2).finrank_eq
    rw [dim, Module.finrank_pi, Fintype.card_fin] at he
    exact he.symm
  subst n
  have he : finrank K (lieSpace E.total E.origin) = 2 := by
    rw [Q484.Rank.extension_lie_dimension E, degree.degree E hu, dim]
  obtain ⟨B,h,hb,hpull⟩ := elliptic_adapted_parameters E he D hd
  exact ⟨D,B,h,hd,hb,hpull⟩

#print axioms elliptic_universal_parameters
end Q484.Unnumbered
