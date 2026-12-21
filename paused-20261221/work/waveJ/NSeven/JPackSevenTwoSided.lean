import JPackSevenSaturationPower
import JPackSevenReductionSup
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] [IsNoetherianRing R]

theorem n7_distance_two_sided (p : ℕ) [Fact p.Prime] (L : Type)
    [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] (π z : R) :
    let J := JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))
    ∃ N : ℕ, ∀ f : R →+* valuationSubring p L,
      ‖(f z : L)‖ ≤ n7_reduction_sup f J ∧
      ‖(f π : L)‖ ^ N * n7_reduction_sup f J ≤ ‖(f z : L)‖ := by
  intro J
  obtain ⟨N,hN⟩ := n7_hyperplane_power π z
  obtain ⟨k,q,hq,hm⟩ := n7_generators J
  refine ⟨N,fun f => ?_⟩
  rw [n7_reduction_normalized]
  constructor
  · have hz : z ∈ J := by
      refine ⟨0,?_⟩
      rw [pow_zero,one_mul]
      exact Ideal.subset_span (show z ∈ Set.range (fun _ : Unit => z) from ⟨(),rfl⟩)
    unfold n7_ideal_distance
    apply le_csSup _ (show ‖(f z : L)‖ ∈ (fun x => ‖(f x : L)‖) '' (J : Set R) from ⟨z,hz,rfl⟩)
    refine ⟨1,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact (f x).property
  · rw [n7_distance_max f J q hq]
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(f (q i) : L)‖)
    obtain ⟨b,hb⟩ := hN (q i) (hm i)
    have he := congrArg f hb
    rw [map_mul,map_pow,map_mul] at he
    have hev : (f π : L) ^ N * (f (q i) : L) = (f z : L) * (f b : L) :=
      congrArg (fun v : valuationSubring p L => (v : L)) he
    rw [hi,← norm_pow,← norm_mul,hev,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (f b).property

theorem n7_distance_on_chart {I : Type}
    (D : Ideal (MvPolynomial I (valuationSubring p L)))
    (φ : R →+* (MvPolynomial I (valuationSubring p L) ⧸ D)) (π z : R)
    (ρ : valuationSubring p L) (i : I)
    (hπ : φ π = Ideal.Quotient.mk D (MvPolynomial.C ρ))
    (hz : φ z = Ideal.Quotient.mk D (MvPolynomial.X i)) :
    let J := JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))
    ∃ N : ℕ, ∀ a : I → valuationSubring p L, ∀ he : ∀ x ∈ D, MvPolynomial.aeval a x = 0,
      let d := n7_reduction_sup ((chartEval a D he).comp φ) J
      ‖(a i : L)‖ ≤ d ∧ ‖(ρ : L)‖ ^ N * d ≤ ‖(a i : L)‖ := by
  intro J
  obtain ⟨N,hN⟩ := n7_distance_two_sided p L π z
  refine ⟨N,fun a he => ?_⟩
  have h := hN ((chartEval a D he).comp φ)
  simp only [RingHom.comp_apply,hπ,hz,chartEval_C,chartEval_X] at h
  exact h

end Q484.PackSeven
