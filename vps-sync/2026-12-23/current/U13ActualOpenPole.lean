import Q484.HeightFull.RankAnalyticLift
import Q484.Height.BernardiProjectiveGlobal

namespace Q484.Height
open Filter Topology
local instance u13OpenPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem u13_actual_open_pole (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (_hW : W.Δ ≠ 0) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    ∃ U : Set (bernardiFibre W p), IsOpen U ∧ 0 ∈ U ∧
      ∀ A : (W.map (Int.castRingHom ℚ)).Point, A ≠ 0 →
        bernardiActualPoint W p.val A ∈ U →
        bernardiY A ≠ 0 ∧
        ‖(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])‖ < 1 ∧
        ‖(bernardiY A : ℚ_[p.val])⁻¹‖ < 1 ∧
        bernardiVal p.val (bernardiX A) < 0 ∧ p.val ∣ (bernardiX A).den := by
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  obtain ⟨x,y,z,cx,cy,cz,hx,hy,hz,hlift⟩ := rankAnalyticLift W (fun _ => rfl) p
  obtain ⟨ny,hr,hs⟩ := bernardi_actual_origin W p.val
    (bernardi_actual_topology W p.val x y z cx cy cz hx hy hz hlift)
  have pole := bernardi_pole_projective p.val _ (W.map (Int.castRingHom ℚ))
    bernardiX bernardiY _ _ hr hs ny
    (Eventually.of_forall fun A ha => by
      obtain ⟨h,_⟩ := bernardi_coordinates _ (AddMonoidHom.id (W.map (Int.castRingHom ℚ)).Point)
        Function.injective_id A ha
      exact h.1)
    (Eventually.of_forall fun _ _ => rfl) (Eventually.of_forall fun _ _ => rfl)
  have small : ‖(0 : ℚ_[p.val])‖ < 1 := by simp
  have common := ny.and ((hr.norm.eventually (gt_mem_nhds small)).and
    ((hs.norm.eventually (gt_mem_nhds small)).and pole))
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp common
  obtain ⟨U,hUV,hopen,hzero⟩ := mem_nhds_iff.mp hV
  refine ⟨U,hopen,hzero,?_⟩
  intro A ha hA
  obtain ⟨yn,r,s,v⟩ := @hsub A (show bernardiActualPoint W p.val A ∈ V from hUV hA)
  have hv := v ha
  refine ⟨yn ha,r,s,hv,?_⟩
  have nx : bernardiX A ≠ 0 := by
    intro h
    simp [h] at hv
  rw [bernardiVal_eq p.val _ nx, ← WithTop.coe_zero, WithTop.coe_lt_coe,
    padicValRat_def] at hv
  apply (dvd_iff_multiplicity_ne_zero (bernardiX A).den_nz).mpr
  omega
end Q484.Height
