import Q484.HeightFull.RankArchTorusMarked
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

theorem rankArchTorusMarkedRow (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : Type} [AddCommGroup H] (row : I → G →+ H) (ι : B →+ H)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι (β.symm (a.1 i)).val)
    (hinj : Function.Injective (fun z : killedBy N B => ι z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, row j.val.1 a ≠ 0 → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, row j.val.1 a ≠ 0 → row j.val.1 b ≠ 0 → row j.val.1 (a+b) ≠ 0 →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp (gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, row j.val.1 a ≠ 0 ∧ 
      ρ j ((basis.symm (0,b)).val+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) (hq : ∀ i, row i Q = ι (β.symm (r i)).val) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : Y) (i : I), row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  obtain ⟨c,f,h⟩ := rankArchTorusMarked e β coord σ root p hpN n gamma hg R Q hQ basis
    row ι ht hinj hN hR ρ V nz law base axis r
  exact ⟨c,f,rankArchTorusRow_orbit e β basis row ι ht Q r hq c f,h⟩

#print axioms rankArchTorusMarkedRow
end
end Q484.HeightGrid
