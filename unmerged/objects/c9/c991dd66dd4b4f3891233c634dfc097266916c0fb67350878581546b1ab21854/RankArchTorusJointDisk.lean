import Q484.HeightFull.RankArchTorusJoint
import Q484.HeightFull.RankArchTorusRowDisk
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusJointDisk (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (H : AddSubgroup B) (param : Q484.HeightDisk.parameterDisk p K ≃+ H)
    (π : I → G →+ B)
    (ht : ∀ (a : Row × Cent) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N) (small : ∀ i, π i R ∈ H)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j,
      (∀ u, rankArchTorusRow (π j.val.1) H u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u t, rankArchTorusRow (π j.val.1) H u ≠ 0 → rankArchTorusRow (π j.val.1) H t ≠ 0 → rankArchTorusRow (π j.val.1) H (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u, rankArchTorusRow (π j.val.1) H u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, rankArchTorusRow (π j.val.1) H a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a) :
    ∃ (r : Row) (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), rankArchTorusRow (π i) H (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      QuotientAddGroup.mk' H (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : Y) (j : J),
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    rankArchTorusRow (π j.val.1) H g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  obtain ⟨hinj,hR,r,hq⟩ := rankArchTorusRow_disk p H param hpN β π R Q n hQ small
  refine ⟨r,rankArchTorusJoint e β coord σ root p hpN n gamma hg R Q hQ basis
    (fun i => rankArchTorusRow (π i) H) (QuotientAddGroup.mk' H) ?_ hinj hN hR
    ρ V laws axis invariant r hq⟩
  intro a i
  exact congrArg (QuotientAddGroup.mk' H) (ht a i)

#print axioms rankArchTorusJointDisk
end
end Q484.HeightGrid
