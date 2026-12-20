import Q484.SingleCrystal.ChainWindowChart

namespace Q484.HeightFull
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)] {i : I}
    {D : EllipticChart J} {P : FW.Periods} {Λ quasi : ℤ × ℤ →+ ℂ}
    {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra F ℂ] {g₂ g₃ : L}

theorem WindowChart.psiCubic_comp (C : WindowChart D P Λ quasi i (markedShort g₂ g₃) F)
    (z : ℂ) (hz : D.S z ≠ 0) :
    D.Y z ^ 2 = 4 * D.X z ^ 3 - algebraMap F ℂ (algebraMap L F g₂) * D.X z -
      algebraMap F ℂ (algebraMap L F g₃) := by
  obtain ⟨he,_⟩ := C.aff z hz
  have eq := (equation_iff _ _).mp he.1
  simp only [markedShort, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_zero,map_neg,map_div₀,map_ofNat] at eq
  linear_combination 4 * eq

theorem WindowChart.psiCubic [Algebra L ℂ] [IsScalarTower L F ℂ]
    (C : WindowChart D P Λ quasi i (markedShort g₂ g₃) F) (z : ℂ) (hz : D.S z ≠ 0) :
    D.Y z ^ 2 = 4 * D.X z ^ 3 - algebraMap L ℂ g₂ * D.X z - algebraMap L ℂ g₃ := by
  simpa only [← IsScalarTower.algebraMap_apply L F ℂ] using C.psiCubic_comp z hz

theorem WindowChart.psiLattice {W : WeierstrassCurve.Affine L}
    (C : WindowChart D P Λ quasi i W F) :
    ∃ pp : PeriodPair, Set.range Λ = (pp.lattice : Set ℂ) ∧
      (∀ z, C.u z = 0 ↔ z ∈ pp.lattice) ∧ (∀ z, D.S z = 0 ↔ z ∈ pp.lattice) := by
  have hi : LinearIndependent ℝ ![P.a,P.b] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h := P.independent (g 0) (g 1) (by
      simpa [Fin.sum_univ_two,Complex.real_smul] using hg)
    fin_cases j
    · exact h.1
    · exact h.2
  let pp : PeriodPair := ⟨P.a,P.b,hi⟩
  have eq : Set.range Λ = (pp.lattice : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      rw [C.fwData.period_eq k]
      exact pp.mem_lattice.mpr ⟨k.1,k.2,rfl⟩
    · intro hz
      obtain ⟨m,n,h⟩ := pp.mem_lattice.mp hz
      exact ⟨(m,n),(C.fwData.period_eq (m,n)).trans h⟩
  have hu (z : ℂ) : C.u z = 0 ↔ z ∈ pp.lattice := by
    change C.u z = 0 ↔ z ∈ (pp.lattice : Set ℂ)
    rw [← eq]
    exact C.exactness z
  exact ⟨pp,eq,hu,fun z => (C.zeroes z).trans (hu z)⟩

#print axioms WindowChart.psiCubic
#print axioms WindowChart.psiLattice
end Q484.HeightFull
