import JPackSevenChartRing
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {S I : Type} [CommRing S] [Fintype I]

theorem n7_ring_of_chart (M : IntermediateField ℚ_[p] L)
    (O : Subring M) [IsDedekindDomain O] (hball : ∀ b : M, b ∈ O ↔ ‖(b : L)‖ ≤ 1)
    (ι : O →+* valuationSubring p L) (hι : ∀ b : O, (ι b : L) = ((b : M) : L))
    (π : O) (hfac : ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n)
    (ψ : valuationSubring p L →+* S) (x : I → S) (i : I)
    (P : ∀ k : ℕ, (Fin (k+1) → S) → Prop)
    (hcor :
      let c := ψ.comp ι
      let R := N7ChartRing c x
      let g := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
      let J := JPGeoSatIdeal (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => g)))
      Module.Flat O (R ⧸ J) → ∀ k : ℕ, ∀ q : Fin (k+1) → R,
        Ideal.span (Set.range q) = J → P k (fun l => n7_chart_inclusion c x (q l))) :
    n7_ring_data M (ι π) ψ (x i) P := by
  let c := ψ.comp ι
  let R := N7ChartRing c x
  let g := Ideal.Quotient.mk (RingHom.ker (n7_chart_map c x)) (MvPolynomial.X i)
  refine ⟨O,hball,inferInstance,R,inferInstance,n7_chart_noetherian c x,
    inferInstance,π,g,n7_chart_inclusion c x,(hι π).symm,?_,
    n7_chart_coordinate c x i,hfac,hcor⟩
  intro b y he
  have hy : ι b = y := Subtype.ext ((hι b).trans he)
  exact (n7_chart_coefficient c x b).trans (congrArg ψ hy)

end Q484.PackSeven
