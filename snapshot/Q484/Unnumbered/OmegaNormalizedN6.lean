import Q484.Geometry.AdaptedParameters
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true

theorem omegaNormalizedN6 {K : Type} [Field K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] (U : A.left.Opens) (hu : genericPoint A.left ∈ U)
    (s : Fin 3 → Γ(A.left,U))
    (hz : A.left.presheaf.germ U (genericPoint A.left) hu (s 2) ≠ 0) :
    ∃ V : A.left.Opens, genericPoint A.left ∈ V ∧
      ∃ (h : V ≤ U) (t : Fin 3 → Γ(A.left,V)), t 2 = 1 ∧
      ∀ (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ V) (i : Fin 3),
        sectionValue V (t i) x.left hx =
          sectionValue U (s i) x.left (h hx) / sectionValue U (s 2) x.left (h hx) := by
  let z := genericPoint A.left
  let a : A.left.functionField := A.left.presheaf.germ U z hu (s 2)
  obtain ⟨W,hw,b,hb⟩ := A.left.presheaf.exists_germ_eq (x := z) a⁻¹
  let V := U ⊓ W
  have hv : z ∈ V := ⟨hu,hw⟩
  letI : Nonempty V := ⟨⟨_,hv⟩⟩
  have h : V ≤ U := inf_le_left
  have g : V ≤ W := inf_le_right
  let r := fun i => A.left.presheaf.map (homOfLE h).op (s i)
  let u := A.left.presheaf.map (homOfLE g).op b
  have inv : r 2 * u = 1 := by
    apply A.left.germToFunctionField_injective V
    change A.left.presheaf.germ V z hv (r 2 * u) = A.left.presheaf.germ V z hv 1
    rw [map_mul, map_one]
    unfold r u
    rw [A.left.presheaf.germ_res_apply (homOfLE h) _ hv (s 2),
      A.left.presheaf.germ_res_apply (homOfLE g) _ hv b, hb]
    exact mul_inv_cancel₀ (show a ≠ 0 from hz)
  refine ⟨V,hv,h,fun i => r i * u,inv,?_⟩
  intro x hx i
  rw [← sectionValue_restrict A x h (s i) hx, ← sectionValue_restrict A x h (s 2) hx]
  have e : sectionValue V (r 2) x.left hx * sectionValue V u x.left hx = 1 := by
    simpa only [sectionValue, map_mul, map_one] using
      congrArg (fun d => sectionValue V d x.left hx) inv
  have nz : sectionValue V (r 2) x.left hx ≠ 0 := by
    intro he
    rw [he, zero_mul] at e
    exact zero_ne_one e
  apply (eq_div_iff nz).mpr
  have eq : r i * u * r 2 = r i := by rw [mul_assoc, mul_comm u, inv, mul_one]
  simpa only [sectionValue, map_mul, r] using
    congrArg (fun d => sectionValue V d x.left hx) eq

#print axioms omegaNormalizedN6
end
end Q484.Unnumbered
