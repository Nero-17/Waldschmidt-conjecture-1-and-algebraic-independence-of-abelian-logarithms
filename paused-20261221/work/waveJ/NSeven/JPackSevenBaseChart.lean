import JPackSevenN40
import JPackSevenBaseChange
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {S : Type} [CommRing S] {k : ℕ}

def finite_chart_presentation (M : IntermediateField ℚ_[p] L)
    (ρ : valuationSubring p L) (ψ : valuationSubring p L →+* S)
    (gS : S) (x : Fin (k+1) → S) (P : Prop) : Prop :=
  ∃ (O : Subring M), (∀ b : M, b ∈ O ↔ ‖(b : L)‖ ≤ 1) ∧
    IsDedekindDomain O ∧ ∃ (R : Type) (ring : CommRing R),
    letI : CommRing R := ring
    ∃ alg : Algebra O R,
    letI : Algebra O R := alg
    ∃ (π : O) (g : R) (f : R →+* S) (q : Fin (k+1) → R),
      ((π : M) : L) = (ρ : L) ∧
      (∀ (b : O) (y : valuationSubring p L), ((b : M) : L) = (y : L) →
        f (algebraMap O R b) = ψ y) ∧
      f g = gS ∧ (∀ l, f (q l) = x l) ∧
      (∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n) ∧
      (∀ l, q l ∈ Ideal.comap (algebraMap R (Localization.Away (algebraMap O R π)))
        (Ideal.map (algebraMap R (Localization.Away (algebraMap O R π)))
          (Ideal.span (Set.range (fun _ : Unit => g))))) ∧
      (Module.Flat O (R ⧸ JPGeoSatIdeal (algebraMap O R π)
        (Ideal.span (Set.range (fun _ : Unit => g)))) → P)

theorem finite_chart_presentation.apply_flat {M : IntermediateField ℚ_[p] L}
    {ρ : valuationSubring p L} {ψ : valuationSubring p L →+* S}
    {gS : S} {x : Fin (k+1) → S} {P : Prop}
    (h : finite_chart_presentation M ρ ψ gS x P) :
    (∀ l, x l ∈ JPGeoSatIdeal (ψ ρ) (Ideal.span (Set.range (fun _ : Unit => gS)))) ∧ P := by
  obtain ⟨O,_,hO,R,ring,rest⟩ := h
  letI : CommRing R := ring
  letI : IsDedekindDomain O := hO
  obtain ⟨alg,rest'⟩ := rest
  letI : Algebra O R := alg
  obtain ⟨π,g,f,q,hπ,hcoeff,hg,hx,hfac,hq,hcor⟩ := rest'
  obtain ⟨hflat,hm⟩ := flat_model_base_change π g f hfac q hq
  refine ⟨?_, hcor hflat⟩
  intro l
  have hh := hm l
  rw [hcoeff π ρ hπ,hg,hx l] at hh
  exact hh

end Q484.PackSeven
