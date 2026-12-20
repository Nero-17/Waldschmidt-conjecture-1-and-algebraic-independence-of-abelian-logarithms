import Q484.HeightFull.RankAnalyticLift
namespace Q484.Height
open Filter Topology WeierstrassCurve.Affine
open scoped Classical

private theorem rankConeCompact {G F : Type} [NormedField F] [ProperSpace F]
    (X Y Z : G → F) (H : F × F × F → F) (c : Continuous H)
    (nonzero : ∀ a, Y a ≠ 0 ∨ Z a ≠ 0)
    (he : ∀ a (t : F), H (t * X a,t * Y a,t * Z a) = 0)
    (hs : ∀ x y z, H (x,y,z) = 0 → ‖(x,y,z)‖ = 1 →
      ∃ a : G × Fˣ, ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1) = (x,y,z)) :
    @CompactSpace G (rankConeTopology X Y Z) := by
  let S := Metric.sphere (0 : F × F × F) 1 ∩ {v | H v = 0}
  have hc : IsCompact S := (isCompact_sphere _ _).inter_right (isClosed_eq c continuous_const)
  let v := fun a : G × Fˣ =>
    ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
  letI : TopologicalSpace (G × Fˣ) := TopologicalSpace.induced v inferInstance
  letI : TopologicalSpace G := rankConeTopology X Y Z
  have hp : Continuous (Prod.fst : G × Fˣ → G) := continuous_coinduced_rng
  have cc : IsCompact (v ⁻¹' S) := by
    rw [isCompact_induced_iff]
    rw [Set.image_preimage_eq_of_subset]
    · exact hc
    · rintro ⟨x,y,z⟩ ⟨h1,h2⟩
      exact hs x y z h2 (by simpa [Metric.mem_sphere] using h1)
  have eq : Prod.fst '' (v ⁻¹' S) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    have nz : (X a,Y a,Z a) ≠ (0 : F × F × F) := by
      intro h
      rcases nonzero a with hy|hz
      · exact hy (congrArg (fun u => u.2.1) h)
      · exact hz (congrArg (fun u => u.2.2) h)
    obtain ⟨k,hk⟩ : ∃ k : F, ‖k‖ = ‖(X a,Y a,Z a)‖ := by
      rw [Prod.norm_def,Prod.norm_def]
      rcases max_choice ‖X a‖ (max ‖Y a‖ ‖Z a‖) with hx|hx
      · exact ⟨_,hx.symm⟩
      · rw [hx]
        rcases max_choice ‖Y a‖ ‖Z a‖ with hy|hz
        · exact ⟨_,hy.symm⟩
        · exact ⟨_,hz.symm⟩
    have nk : k ≠ 0 := norm_pos_iff.mp (hk.symm ▸ norm_pos_iff.mpr nz)
    refine ⟨(a,Units.mk0 k⁻¹ (inv_ne_zero nk)),⟨?_,he a k⁻¹⟩,rfl⟩
    rw [Metric.mem_sphere,dist_zero_right]
    change ‖k⁻¹ • (X a,Y a,Z a)‖ = 1
    rw [norm_smul,norm_inv,← hk,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nk)]
  exact ⟨eq ▸ cc.image hp⟩

#print axioms rankConeCompact
end Q484.Height
