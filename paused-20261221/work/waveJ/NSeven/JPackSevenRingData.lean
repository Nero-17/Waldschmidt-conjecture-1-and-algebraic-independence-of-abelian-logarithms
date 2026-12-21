import JPackSevenGenerators
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {S : Type} [CommRing S]

def n7_ring_data (M : IntermediateField ℚ_[p] L)
    (ρ : valuationSubring p L) (ψ : valuationSubring p L →+* S)
    (gS : S) (P : ∀ k : ℕ, (Fin (k+1) → S) → Prop) : Prop :=
  ∃ (O : Subring M), (∀ b : M, b ∈ O ↔ ‖(b : L)‖ ≤ 1) ∧
    IsDedekindDomain O ∧ ∃ (R : Type) (ring : CommRing R),
    letI : CommRing R := ring
    IsNoetherianRing R ∧ ∃ alg : Algebra O R,
    letI : Algebra O R := alg
    ∃ (π : O) (g : R) (f : R →+* S),
      ((π : M) : L) = (ρ : L) ∧
      (∀ (b : O) (y : valuationSubring p L), ((b : M) : L) = (y : L) →
        f (algebraMap O R b) = ψ y) ∧
      f g = gS ∧
      (∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n) ∧
      (let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => g)))
       Module.Flat O (R ⧸ J) → ∀ k : ℕ, ∀ q : Fin (k+1) → R,
         Ideal.span (Set.range q) = J → P k (fun l => f (q l)))

theorem n7_ring_data.present {M : IntermediateField ℚ_[p] L}
    {ρ : valuationSubring p L} {ψ : valuationSubring p L →+* S}
    {gS : S} {P : ∀ k : ℕ, (Fin (k+1) → S) → Prop}
    (h : n7_ring_data M ρ ψ gS P) :
    ∃ k : ℕ, ∃ x : Fin (k+1) → S, finite_chart_presentation M ρ ψ gS x (P k x) := by
  obtain ⟨O,hball,hO,R,ring,rest⟩ := h
  letI : CommRing R := ring
  obtain ⟨hnoeth,alg,rest'⟩ := rest
  letI : IsNoetherianRing R := hnoeth
  letI : Algebra O R := alg
  obtain ⟨π,g,f,hπ,hcoeff,hg,hfac,hcor⟩ := rest'
  obtain ⟨k,q,hspan,hq⟩ := n7_generators
    (JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => g))))
  refine ⟨k,fun l => f (q l),O,hball,hO,R,ring,alg,π,g,f,q,hπ,hcoeff,hg,
    fun _ => rfl,hfac,?_,fun hflat => hcor hflat k q hspan⟩
  intro l
  rw [← JPGeoSatIdeal_eq_comap_map]
  exact hq l

end Q484.PackSeven
