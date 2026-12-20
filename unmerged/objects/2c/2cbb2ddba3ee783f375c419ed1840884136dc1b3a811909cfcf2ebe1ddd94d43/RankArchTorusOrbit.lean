import Q484.HeightFull.RankArchTorusShift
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

theorem rankArchTorusOrbit (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ ≤ ((p:ℝ)^2)⁻¹)
    (χ : J → G →+ Additive Kˣ) (R Q : G) (hQ : N • Q = R)
    (hR : ∀ j, ((χ j R).toMul : K) = NormedSpace.exp ((n:K) * gamma j))
    (basis : killedBy N G ≃+ TorsionCoords I N)
    (axis : ∀ b j, ((χ j (basis.symm (0,b)).val).toMul : K) = σ ((root (b j)).val.toMul : F))
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    ((χ j (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm))).toMul : K) =
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) := by
  choose c _ hc using fun j => rankArchTorusPower p N hpN n (gamma j) (hg j) (χ j) R Q hQ (hR j) σ root
  choose f hf u  let tors : (Row × Cent) →+ G :=
    { toFun := fun a => (basis.symm a).val
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro a b; rw [map_add]; rfl }
  exact rankArchTorusShift e β coord σ root p hpN n gamma hg χ R Q hQ hR
    tors (fun a => (basis.symm a).property) axis r

#print axioms rankArchTorusOrbit
end
end Q484.HeightGrid
