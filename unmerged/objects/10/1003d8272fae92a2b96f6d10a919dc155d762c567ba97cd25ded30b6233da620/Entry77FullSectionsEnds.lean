import Q484.CrystalFull.JetModelInterpolate
namespace Q484.Katz
open Q484.CrystalFull
variable {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K]

theorem entry77FullSectionsEnds (φ : F →+* K) (E₀ E₁ : WeierstrassCurve F) (u : F) (hu : u ≠ 0) :
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:F)⁻¹
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := W₀.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    U = E₀.map φ ∧ V = E₁.map φ ∧
      φ ((A ()).eval 0)/2 = U.c₄/24 ∧ φ ((A ()).eval u)/2 = V.c₄/24 := by
  intro W₀ A U V
  have ev (x : F) :
      W₀.map ((Polynomial.evalRingHom (φ x)).comp (Polynomial.mapRingHom φ)) =
        (W₀.map (Polynomial.evalRingHom x)).map φ := by
    ext1 <;> exact Polynomial.eval_map_apply φ x
  have g (x : F) : φ ((A ()).eval x)/2 =
      ((W₀.map (Polynomial.evalRingHom x)).map φ).c₄/24 := by
    unfold A
    rw [Polynomial.eval_mul,Polynomial.eval_C,map_mul,map_inv₀,map_ofNat,
      WeierstrassCurve.map_c₄,WeierstrassCurve.map_c₄,Polynomial.coe_evalRingHom]
    ring
  have h₀ := ev 0
  rw [map_zero] at h₀
  refine ⟨h₀.trans ?_, (ev u).trans ?_,?_,?_⟩
  · rw [show W₀.map (Polynomial.evalRingHom 0) = E₀ from jetModelInterpolate_center E₀ E₁ u]
  · rw [show W₀.map (Polynomial.evalRingHom u) = E₁ from jetModelInterpolate_endpoint E₀ E₁ u hu]
  · unfold U
    rw [h₀]
    exact g 0
  · unfold V
    rw [ev u]
    exact g u
#print axioms entry77FullSectionsEnds
end Q484.Katz
