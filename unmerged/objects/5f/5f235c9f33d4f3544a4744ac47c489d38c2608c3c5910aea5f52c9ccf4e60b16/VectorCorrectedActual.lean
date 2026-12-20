import Q484.HeightFull.VectorChordActual
import Q484.HeightFull.VectorCorrectedGlobal

namespace Q484.Height.MarkedProjection
open Q484.HeightGrid
open Q484.HeightFull Filter Topology

theorem vectorCorrectedActual {A G : Type} [AddCommGroup A] [AddCommGroup G]
    {S X Y ζ g : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (s : A → G) (i : ℂ →+ G) (π : G →+ A) (hi : Function.Injective i)
    (vert : ∀ c, π (i c) = 0) (proj : ∀ a, π (s a) = a)
    (kernel : ∀ x, π x = 0 → ∃ c, i c = x)
    (r : ℂ → G) (e : ℂ → ℂ)
    (os : ∀ z ∉ L.lattice, s (u (-z)) = -s (u z))
    (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + e a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (tr : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), s (u z) - r z = i (g z + 1 / (-2*X z/Y z)))
    (regular : ∀ T : G → ℂ, (∀ x, π x = 0 → i (T x) = x) →
      (∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
        AnalyticAt ℂ (fun a => T (s (u a) + s (u w) - s (u (a+w)))) z) ∧
      (∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+s (u w)-s (u (z+w)))) 0) ∧
      ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (s (u z)+s (u w)-r (z+w))) (-w)) :
    ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      s (u z) + s (u w) = s (u (z+w)) - i (coverSlope X Y z w) := by
  obtain ⟨T,read,tn,tt⟩ := vectorChordKernel s i π hi vert proj kernel
  obtain ⟨reg,left,right⟩ := regular T read
  refine vectorChordIdentity h d u zeroes s i T
    (fun z w _ _ _ => vectorChordReadback u s i π T proj read z w) ?_
  intro z w hz hw ha
  obtain ⟨correction,analytic,transition⟩ := tr
  refine vectorCorrectedGlobal L i T (fun a => s (u a)) r ζ e (fun a => -2*X a/Y a) correction
    tn tt os oz ?_ pz az (vectorZetaPole d h.simple) analytic transition reg left right z w
      (mt (lat z).mpr hz) (mt (lat w).mpr hw) (mt (lat _).mpr ha)
  intro a ha b _
  rw [map_add,(lat a).mpr ha,add_zero]

#print axioms vectorCorrectedActual
end Q484.Height.MarkedProjection




