import Q484.CrystalFull.TransportArrowFunctor

namespace Q484.Crystal
open CategoryTheory
universe u v w t

/-- U15comm 在原文 2860–2863 调用 u15GeometricArrowComm。
取同一特殊纤维 X 上 α 与 q-Frob 对应的 β、φ，以几何点作用消去
pts、hb、hσ、hβφ、hφβ 和这两个复合的 faithful。由 U15MarkedPointAction
的标记好点见证消去 marked。用同一晶体函子 F 和参考列 x 识别两矩阵。 -/
theorem u15GeometricArrowComm {C : Type v} [Category.{w} C] {X : C}
    {L : Type u} [CommRing L] {P : Type t} [AddCommGroup P]
    (β φ : X ⟶ X) (pts : (X ⟶ X) → (P →+ P)) (b σ : P →+ P)
    (hb : pts β = b) (hσ : pts φ = σ)
    (hβφ : pts (β ≫ φ) = (pts φ).comp (pts β))
    (hφβ : pts (φ ≫ β) = (pts β).comp (pts φ))
    (faithful : pts (β ≫ φ) = pts (φ ≫ β) → β ≫ φ = φ ≫ β)
    (marked : b.comp σ = σ.comp b)
    (F : Cᵒᵖ ⥤ ModuleCat.{u} L) (x : (L × L) ≃ₗ[L] F.obj (.op X)) :
    arrowCrysMatrix F x x β * arrowCrysMatrix F x x φ =
      arrowCrysMatrix F x x φ * arrowCrysMatrix F x x β := by
  have eq : β ≫ φ = φ ≫ β := by
    apply faithful
    rw [hβφ, hφβ, hb, hσ, marked]
  exact (arrowCrysMatrix_comp F x x x φ β).symm.trans
    ((congrArg (arrowCrysMatrix F x x) eq.symm).trans (arrowCrysMatrix_comp F x x x β φ))

#print axioms u15GeometricArrowComm
end Q484.Crystal
