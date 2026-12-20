import Q484.HeightFull.RankArchTorusSubgroup
import Q484.HeightFull.RankArchTorusJoint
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

theorem rankArchTorusSubgroupJoint (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (U : AddSubgroup G) (hT : killedBy N G ≤ U) (hr : R ∈ U) (hq : Q ∈ U)
    (H : AddSubgroup B) (free : ∀ b ∈ H, N • b = 0 → b = 0)
    (π : I → G →+ B)
    (ht : ∀ (a : Row × Cent) (i : I), π i (basis.symm a).val = (β.symm (a.1 i)).val)
    (hN : 4 < N * N) (small : ∀ i, π i R ∈ H)
    (div : ∀ i, ∃ b ∈ H, N • b = n • π i R)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j,
      (∀ u ∈ U, rankArchTorusRow (π j.val.1) H u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u ∈ U, ∀ t ∈ U, rankArchTorusRow (π j.val.1) H u ≠ 0 → rankArchTorusRow (π j.val.1) H t ≠ 0 → rankArchTorusRow (π j.val.1) H (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u ∈ U, rankArchTorusRow (π j.val.1) H u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, a ∈ U → ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, a ∈ U → rankArchTorusRow (π j.val.1) H a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a) :
    ∃ (r : Row) (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), rankArchTorusRow (π i) H (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      QuotientAddGroup.mk' H (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : Y) (j : J),
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    rankArchTorusRow (π j.val.1) H g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  obtain ⟨r,he⟩ := rankArchTorusRow_division β π H (n • R) Q hQ
    (fun i => by rw [map_nsmul]; exact div i)
  refine ⟨r,rankArchTorusJoint e β coord σ root p hpN n gamma hg (⟨R,hr⟩ : U) (⟨Q,hq⟩ : U)
    (rankArchTorusLift U hr hq hQ) (rankArchTorusBasis U hT basis)
    (fun i => (rankArchTorusRow (π i) H).comp U.subtype) (QuotientAddGroup.mk' H)
    (fun a i => congrArg (QuotientAddGroup.mk' H) (ht a i))
    (rankArchTorusRow_inj H free) hN (fun i => (rankArchTorusRow_zero (π i) H R).mpr (small i))
    (fun j u => ρ j u.val) (fun j u => V j u.val) ?_ ?_ ?_ r he⟩
  · intro j
    obtain ⟨ne,mul,u,hu,hn,he⟩ := laws j
    exact ⟨fun a => ne a.val a.property,
      fun a b => mul a.val a.property b.val b.property,⟨u,hu⟩,hn,he⟩
  · exact fun b j a => axis b j a.val a.property
  · exact fun b j a => invariant b j a.val a.property

#print axioms rankArchTorusSubgroupJoint
end
end Q484.HeightGrid
