import Q484.HeightFull.RankArchTorusReceive
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "Y" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusReceiveOrbit (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (good : J → G → Prop)
    (avoid : ∀ j (S : Finset G), S.card ≤ 4 → ∃ a, ∀ b ∈ S, good j (a+b))
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, good j a → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, good j a → good j b → good j (a+b) →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, good j a ∧ good j (R+a) ∧
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp ((n:K)*gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, good j a ∧ good j ((basis.symm (0,b)).val+a) ∧
      ρ j ((basis.symm (0,b)).val+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    good j g → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  let tors : (Row × Cent) →+ G :=
    { toFun := fun a => (basis.symm a).val
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  exact rankArchTorusReceive e β coord σ root p hpN n gamma hg R Q hQ tors
    (fun a => (basis.symm a).property) good avoid ρ V nz law base axis r

#print axioms rankArchTorusReceiveOrbit
end
end Q484.HeightGrid
