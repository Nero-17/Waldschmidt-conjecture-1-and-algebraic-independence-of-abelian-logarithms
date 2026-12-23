import Q484Recovery016
import Q484Recovery021

open Q484.Geometry Q484.Main
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem n7_sat_principal_image {S B : Type} [CommRing S] [CommRing B]
    (θ : S →+* B) (π z : S) :
    Ideal.map θ (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) ≤
      JPGeoSatIdeal (θ π) (Ideal.span (Set.range (fun _ : Unit => θ z))) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  obtain ⟨n,hn⟩ := hx
  rw [Ideal.mem_comap]
  refine ⟨n,?_⟩
  rw [← map_pow,← map_mul]
  have mem := Ideal.mem_map_of_mem θ hn
  rw [Ideal.map_span,← Set.range_comp] at mem
  exact mem

private theorem n7_sup_image_le {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] {S B : Type} [CommRing S] [CommRing B]
    (θ : S →+* B) (G : B →+* valuationSubring p L)
    (I : Ideal S) (J : Ideal B) (h : Ideal.map θ I ≤ J) :
    n7_reduction_sup (G.comp θ) I ≤ n7_reduction_sup G J := by
  rw [n7_reduction_normalized,n7_reduction_normalized,n7_ideal_distance,n7_ideal_distance]
  apply csSup_le
  · exact ⟨_,0,I.zero_mem,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    apply le_csSup
    · refine ⟨1,?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact (G y).property
    · exact ⟨θ x,h (Ideal.mem_map_of_mem θ hx),rfl⟩

theorem n7_saturated_overlap_bound {p : ℕ} [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] {R S : Type} [CommRing R] [CommRing S]
    (π z t : R) (π' z' : S) (u : Localization.Away t) (θ : S →+* Localization.Away t)
    (F : R →+* valuationSubring p L) (F' : S →+* valuationSubring p L)
    (G : Localization.Away t →+* valuationSubring p L) :
    let m := algebraMap R (Localization.Away t)
    m t * u = 1 → θ π' = m π → θ z' = m z * u →
    G.comp m = F → G.comp θ = F' → ‖(F t : L)‖ = 1 →
    let I := JPGeoSatIdeal π' (Ideal.span (Set.range (fun _ : Unit => z')))
    let J := JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))
    let T := JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m z * u)))
    Ideal.map θ I ≤ T ∧ Ideal.map θ I ≤ Ideal.map m J ∧
      n7_reduction_sup F' I ≤ n7_reduction_sup F J := by
  intro m hu hπ hz hF hF' ht I J T
  have incl : Ideal.map θ I ≤ T := by
    have h := n7_sat_principal_image θ π' z'
    rw [hπ,hz] at h
    exact h
  have mapped : Ideal.map m J = T :=
    (n7_overlap_hyperplane π z t).trans (n7_recovery016_unit (m π) (m z) (m t) u hu)
  refine ⟨incl,incl.trans mapped.ge,?_⟩
  have nt : ‖(G (m t) : L)‖ = 1 := by
    rw [show G (m t) = F t from DFunLike.congr_fun hF t,ht]
  obtain ⟨w,hw,dist⟩ := n7_overlap_normalized_distance π z t G nt
  have wu : w = u := left_inv_eq_right_inv (mul_comm w (m t) |>.trans hw) hu
  subst w
  rw [← hF',← hF]
  exact (n7_sup_image_le θ G I T incl).trans dist.le

#print axioms n7_saturated_overlap_bound
end Q484.PackSeven
