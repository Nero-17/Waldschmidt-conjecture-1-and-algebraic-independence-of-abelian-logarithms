import Q484.CrystalFull.TransportArrowSubordinate20
namespace Q484.CrystalFull
open PrimeSpectrum

theorem torsorSubordinate22 {A : Type*} [CommRing A] (c : A)
    (U V : Set (PrimeSpectrum A)) (hu : IsOpen U) (hv : IsOpen V)
    (cover : ∀ P : PrimeSpectrum A, c ∈ P.asIdeal → P ∈ U ∧ P ∈ V) :
    ∃ e : A, IsCoprime c (1-c*e) ∧
      (basicOpen (1-c*e) : Set (PrimeSpectrum A)) ⊆ U ∩ V := by
  have ht : Ideal.span {c} ⊔ vanishingIdeal (U ∩ V)ᶜ = (⊤ : Ideal A) := by
    by_contra hn
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn
    let P : PrimeSpectrum A := ⟨m,hm.isPrime⟩
    have hc : c ∈ P.asIdeal := (sup_le_iff.mp hle).1 (Ideal.subset_span (Set.mem_singleton _))
    have out : P ∈ (U ∩ V)ᶜ := by
      rw [← (hu.inter hv).isClosed_compl.closure_eq, ← zeroLocus_vanishingIdeal_eq_closure]
      exact (sup_le_iff.mp hle).2
    exact out (cover P hc)
  have one : (1:A) ∈ Ideal.span {c} ⊔ vanishingIdeal (U ∩ V)ᶜ := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp one
  obtain ⟨e,rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine ⟨e, ⟨e,1, by ring⟩, ?_⟩
  rw [show 1-c*e = b by rw [←hab]; ring]
  intro P hP
  by_contra h
  exact (mem_basicOpen b P).mp hP ((mem_vanishingIdeal _ _).mp hb P h)
#print axioms torsorSubordinate22
end Q484.CrystalFull
