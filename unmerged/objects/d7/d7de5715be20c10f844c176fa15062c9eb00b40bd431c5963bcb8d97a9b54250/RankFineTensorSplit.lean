import Q484.HeightFull.RankFineNatural
import Q484.HeightFull.RankFinePrimary
import Q484.HeightFull.RankFineSplit
import Q484.HeightFull.RankFineLocal

namespace Q484.Height
open scoped TensorProduct
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X G : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup X] [AddCommGroup G] [Finite ↥(Submodule.torsion ℤ G)]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

theorem rankFineTensorSplit
    (basis : Module.Basis I ℤ (G ⧸ Submodule.torsion ℤ G)) (P : I → G)
    (hp : ∀ i, (Submodule.torsion ℤ G).mkQ (P i) = basis i)
    (actualPoint : G →+ X) (inj : Function.Injective actualPoint) :
    ∃ (d : (ℤ_[p] ⊗[ℤ] G) ≃ₗ[ℤ_[p]] (I → ℤ_[p]) × (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G)))
      (j : (ℤ_[p] ⊗[ℤ] ↥(Submodule.torsion ℤ G)) →+ X)
      (primary : ∀ t, ∃ b : ℕ, p ^ b • j t = 0),
      Function.Injective j ∧
      (∀ i, d (1 ⊗ₜ[ℤ] P i) = (Pi.single i 1,0)) ∧
      (∀ t : Submodule.torsion ℤ G, d (1 ⊗ₜ[ℤ] t.val) = (0,1 ⊗ₜ[ℤ] t)) ∧
      (rankFineLocal p P actualPoint j primary).comp d.toLinearMap =
        rankFineNatural p ((rankFineLimitMap p X).comp actualPoint) := by
  obtain ⟨d,ef,et⟩ := rankFineSplit p basis P hp
  obtain ⟨r,ir,pr,sr,_⟩ := rankFinePrimary p ↥(Submodule.torsion ℤ G)
  let j := actualPoint.comp ((Submodule.torsion ℤ G).subtype.toAddMonoidHom.comp r)
  have primary (t) : ∃ b : ℕ, p ^ b • j t = 0 := by
    obtain ⟨b,hb⟩ := pr t
    refine ⟨b, ?_⟩
    change p ^ b • actualPoint (r t).val = 0
    rw [← map_nsmul, show p ^ b • (r t).val = 0 from congrArg Subtype.val hb, map_zero]
  refine ⟨d,j,primary,fun _ _ h => ir (Subtype.ext (inj h)),ef,et,?_⟩
  exact rankFineNatural_split p P actualPoint (rankFineLimitMap p X) d ef
    (fun t => (r t).val) (fun t => by rw [et,sr])
    (rankFineTorsion ((rankFineLimitMap p X).comp j) primary) (fun _ => rfl)

#print axioms rankFineTensorSplit
end Q484.Height
