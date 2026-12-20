import Mathlib
namespace Q484.CrystalFull
open PrimeSpectrum

theorem transportArrowSubordinate20 {A : Type*} [CommRing A]
    (U V : Set (PrimeSpectrum A)) (hu : IsOpen U) (hv : IsOpen V)
    (cover : U ∪ V = Set.univ) :
    ∃ a b : A, a + b = 1 ∧ (basicOpen a : Set (PrimeSpectrum A)) ⊆ U ∧
      (basicOpen b : Set (PrimeSpectrum A)) ⊆ V := by
  have closed (W : Set (PrimeSpectrum A)) (hw : IsOpen W) :
      zeroLocus (vanishingIdeal Wᶜ : Set A) = Wᶜ :=
    (zeroLocus_vanishingIdeal_eq_closure Wᶜ).trans hw.isClosed_compl.closure_eq
  have ht : vanishingIdeal Uᶜ ⊔ vanishingIdeal Vᶜ = (⊤ : Ideal A) := by
    by_contra hn
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hn
    let P : PrimeSpectrum A := ⟨m,hm.isPrime⟩
    have outU : P ∈ Uᶜ := by
      rw [← closed U hu]
      exact (sup_le_iff.mp hle).1
    have outV : P ∈ Vᶜ := by
      rw [← closed V hv]
      exact (sup_le_iff.mp hle).2
    have hp : P ∈ U ∪ V := by rw [cover]; exact Set.mem_univ _
    exact hp.elim outU outV
  have one : (1 : A) ∈ vanishingIdeal Uᶜ ⊔ vanishingIdeal Vᶜ := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp one
  refine ⟨a,b,hab,?_,?_⟩
  · intro P hP
    by_contra h
    exact (mem_basicOpen a P).mp hP ((mem_vanishingIdeal _ _).mp ha P h)
  · intro P hP
    by_contra h
    exact (mem_basicOpen b P).mp hP ((mem_vanishingIdeal _ _).mp hb P h)

#print axioms transportArrowSubordinate20
end Q484.CrystalFull
