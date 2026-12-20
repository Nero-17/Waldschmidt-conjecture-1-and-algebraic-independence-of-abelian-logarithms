import Q484.HeightFull.RankArchTorusReceiveOrbit
import Q484.HeightFull.RankArchTorusBase
import Q484.HeightFull.RankArchTorusRow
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

theorem rankArchTorusMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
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
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)
    row j.val.1 g ≠ 0 → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  let good (j : J) (g : G) := row j.val.1 g ≠ 0
  have avoid := rankArchTorusRow_avoid β basis row ι ht hinj hN
  obtain ⟨χ,hχ⟩ := MarkedUnit.rankArchTorusCharacterGood good avoid
    (fun j a => σ (ρ j a) / V j a) nz law
  refine rankArchTorusReceiveOrbit e β coord σ root p hpN n gamma hg (n • R) Q hQ basis good avoid ρ V nz law ?_ ?_ r
  · intro j
    obtain ⟨a,ha,he⟩ := base j
    have plus (u : G) (hu : good j u) : good j (R+u) := by
      change row j.val.1 (R+u) ≠ 0
      rw [map_add,hR,zero_add]
      exact hu
    have mul (u : G) : ((χ j (R+u)).toMul : K) = ((χ j R).toMul : K) * ((χ j u).toMul : K) := by
      rw [map_add]; rfl
    have val : ((χ j R).toMul : K) = NormedSpace.exp (gamma j) := by
      apply mul_right_cancel₀ (nz j a ha)
      rw [← he, ← hχ j (R+a) (plus a ha), ← hχ j a ha, mul]
    refine rankArchTorusBaseRadius p n (gamma j) (hg j) R a (good j) (fun u => σ (ρ j u) / V j u) ha ?_
    intro u hu
    refine ⟨plus u hu,?_⟩
    rw [← hχ j (R+u) (plus u hu), ← hχ j u hu, mul,val]
  · intro b j
    obtain ⟨a,ha,hρ,hV⟩ := axis b j
    refine ⟨a,ha,?_,hρ,hV⟩
    change row j.val.1 ((basis.symm (0,b)).val+a) ≠ 0
    rw [map_add,ht]
    simp only [Pi.zero_apply,map_zero,AddSubgroup.coe_zero,zero_add]; exact ha
#print axioms rankArchTorusMarked
end
end Q484.HeightGrid

