import Q484.HeightFull.RankArchTorusShift
import Q484.HeightFull.RankArchTorusCharacter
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

theorem rankArchTorusReceive (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = R)
    (tors : (Row × Cent) →+ G) (kill : ∀ a, N • tors a = 0)
    (good : J → G → Prop)
    (avoid : ∀ j (S : Finset G), S.card ≤ 4 → ∃ a, ∀ b ∈ S, good j (a+b))
    (ρ : J → G → F) (V : J → G → K)
    (nz : ∀ j a, good j a → σ (ρ j a) / V j a ≠ 0)
    (law : ∀ j a b, good j a → good j b → good j (a+b) →
      σ (ρ j (a+b)) / V j (a+b) = σ (ρ j a) / V j a * (σ (ρ j b) / V j b))
    (base : ∀ j, ∃ a, good j a ∧ good j (R+a) ∧
      σ (ρ j (R+a)) / V j (R+a) = NormedSpace.exp ((n:K)*gamma j) * (σ (ρ j a) / V j a))
    (axis : ∀ b j, ∃ a, good j a ∧ good j (tors (0,b)+a) ∧
      ρ j (tors (0,b)+a) = ((root (b j)).val.toMul : F) * ρ j a ∧
      V j (tors (0,b)+a) = V j a)
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    let g := t.1.val • Q + tors t.2
    good j g → σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) *
        V j g = σ (ρ j g) := by
  obtain ⟨χ,hχ⟩ := MarkedUnit.rankArchTorusCharacterGood good avoid
    (fun j a => σ (ρ j a) / V j a) nz law
  have read (j : J) (u a : G) (w : K) (ha : good j a) (hu : good j (u+a))
      (hw : σ (ρ j (u+a)) / V j (u+a) = w * (σ (ρ j a) / V j a)) :
      ((χ j u).toMul : K) = w := by
    apply mul_right_cancel₀ (nz j a ha)
    rw [← hw, ← hχ j (u+a) hu, ← hχ j a ha, map_add]
    rfl
  have hR (j : J) : ((χ j R).toMul : K) = NormedSpace.exp ((n:K) * gamma j) := by
    obtain ⟨a,ha,hra,h⟩ := base j
    exact read j R a _ ha hra h
  have haxis (b : Cent) (j : J) : ((χ j (tors (0,b))).toMul : K) =
      σ ((root (b j)).val.toMul : F) := by
    obtain ⟨a,ha,hba,hρ,hV⟩ := axis b j
    apply read j _ a _ ha hba
    rw [hρ,hV,map_mul,mul_div_assoc]
  obtain ⟨c,f,hf⟩ := rankArchTorusShift e β coord σ root p hpN n gamma hg χ R Q hQ hR tors kill haxis r
  refine ⟨c,f,?_⟩
  intro shift y j t x g h
  have hV : V j g ≠ 0 := fun he => nz j g h (by rw [he,div_zero])
  exact (eq_div_iff hV).mp ((hf y j).symm.trans (hχ j g h))

#print axioms rankArchTorusReceive
end
end Q484.HeightGrid
