import Q484.Rank.WaldschmidtAll

namespace Q484.Rank
open Module Q484.Geometry
open scoped Classical CategoryTheory.MonObj

noncomputable def parameterDifferential (A : AbelianVariety ℚ) {n : ℕ}
    (D : A.parameters (Fin n)) :
    lieSpace A.variety A.origin →ₗ[ℚ] (Fin n → ℚ) where
  toFun v i := Lie.eval A.variety A.origin v (D.germ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same normalized logarithm works for all rational subspaces of the
intrinsic tangent space, expressed by the differentials of its own chart. -/
theorem waldschmidtAllSubgroups.intrinsic_projection (p : ℕ) [Fact p.Prime]
    (A : AbelianVariety ℚ) (h : waldschmidtAllSubgroups p A) :
    ∃ (n : ℕ) (D : A.parameters (Fin n)), A.goodParameters D ∧
      ∃ log : A.pointsOver ℚ_[p] →+ (Fin n → ℚ_[p]),
        A.normalizedLog p D (log.comp (A.extend ℚ_[p])) ∧
        ∀ (Γ : AddSubgroup A.points) (U : Submodule ℚ (lieSpace A.variety A.origin)),
          finrank ℚ_[p] ((Submodule.span ℚ_[p] (Set.range (fun x : Γ =>
            log (A.extend ℚ_[p] x.val)))).map
              (rationalSubspace ℚ_[p] (U.map (parameterDifferential A D))).mkQ) =
            min (finrank ℤ Γ) (finrank ℚ (lieSpace A.variety A.origin) - finrank ℚ U) := by
  obtain ⟨n,D,hD,_,_,log,_,_,_,_,_,hn,_,hq,_⟩ := h
  refine ⟨n,D,hD,log,hn,?_⟩
  intro Γ U
  have hb : Function.Bijective (parameterDifferential A D) := hD.2
  have hd := (LinearEquiv.ofBijective (parameterDifferential A D) hb).finrank_eq
  rw [finrank_pi, Fintype.card_fin] at hd
  have hi : Function.Injective ((parameterDifferential A D).comp U.subtype) :=
    hb.1.comp Subtype.val_injective
  have hu := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hu
  rw [hq Γ (U.map (parameterDifferential A D)), hu, hd]

end Q484.Rank
