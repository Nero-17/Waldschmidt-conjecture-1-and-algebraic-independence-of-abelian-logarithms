import Q484.Unnumbered.OmegaAffineSectionN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve WeierstrassCurve.Projective
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true

theorem omegaRegularN6 {K : Type} [Field K] [CharZero K] (A : Over (Spec (.of K)))
    [IsIntegral A.left] (U : A.left.Opens) (hu : genericPoint A.left ∈ U)
    (s : Fin 3 → Γ(A.left,U))
    (P : ellipticTriple (descentProjective A.left.functionField))
    (hs : ∀ i, A.left.presheaf.germ U (genericPoint A.left) hu (s i) = P.val i)
    (hz : P.val 2 ≠ 0) :
    ∃ V : A.left.Opens, genericPoint A.left ∈ V ∧
      ∃ h : V ≤ U, ∀ (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ V),
      let p := fun i => sectionValue U (s i) x.left (h hx)
      p 2 ≠ 0 ∧ (descentProjective K).Nonsingular p := by
  obtain ⟨V,hv,h,ev⟩ := omegaAffineSectionN6 A U hu s P hs hz
  refine ⟨V,hv,h,?_⟩
  intro x hx p
  obtain ⟨hn,he⟩ := ev x hx
  refine ⟨hn,(ellipticTriple_iff _ p).mpr ⟨?_,(equation_of_Z_ne_zero hn).mpr he⟩⟩
  intro e
  exact hn (congrFun e 2)

#print axioms omegaRegularN6
end
end Q484.Unnumbered
