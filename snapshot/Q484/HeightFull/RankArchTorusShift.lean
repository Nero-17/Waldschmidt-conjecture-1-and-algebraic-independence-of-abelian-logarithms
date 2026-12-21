import Q484.HeightFull.RankArchTorusRadius
import Q484.HeightFull.RankArchShift
import Q484.HeightFull.RankArchTorusPower
import Q484.HeightFull.RankArchRootPair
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

theorem rankArchTorusShift (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (χ : J → G →+ Additive Kˣ) (R Q : G) (hQ : N • Q = R)
    (hR : ∀ j, ((χ j R).toMul : K) = NormedSpace.exp ((n:K) * gamma j))
    (tors : (Row × Cent) →+ G) (kill : ∀ a, N • tors a = 0)
    (axis : ∀ b j, ((χ j (tors (0,b))).toMul : K) = σ ((root (b j)).val.toMul : F))
    (r : Row) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    ∀ (y : Y) (j : J),
    let t := (columnSplit I N (y.toAdd ∘ e.symm)).1
    let x := chosenGeneratorPoint e β coord (fun a => ((root a).val.toMul : F)) (shift y)
    ((χ j (t.1.val • Q + tors t.2)).toMul : K) =
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp (σ (n:F) * σ (x (.inl ())) * gamma j) := by
  choose c _ hc using fun j => rankArchTorusPowerRadius p N hpN n (gamma j) (hg j) (χ j) R Q hQ (hR j) σ root
  choose f hf using fun a j => rankArchTorusLabel σ root (χ j) (tors (a,0)) (kill _)
  refine ⟨c,f,?_⟩
  intro shift y j t x
  have hs := rankArchShift_split e r c (fun _ a _ => f a) y
  have hx : x (.inl ()) = (t.1.val:F)/N := by
    dsimp only [x,chosenGeneratorPoint,shift]
    rw [hs]
  have hy : x (.inr (.inr (j,true))) =
      ((root (t.2.2 j + f t.2.1 j + t.1*c j)).val.toMul : F) := by
    dsimp only [x,chosenGeneratorPoint,shift]
    rw [hs]
    rfl
  have split : tors t.2 = tors (t.2.1,0) + tors (0,t.2.2) := by
    rw [← map_add]
    simp
  have mul (a b : G) : ((χ j (a+b)).toMul : K) =
      ((χ j a).toMul : K) * ((χ j b).toMul : K) := by rw [map_add]; rfl
  have rm (a b : ZMod N) : ((root (a+b)).val.toMul : F) =
      ((root a).val.toMul : F) * ((root b).val.toMul : F) := by rw [map_add]; rfl
  rw [hx,hy,split,mul,mul,hc j,hf,axis,rm,rm]
  simp only [map_mul,map_div₀,map_natCast]
  ring

#print axioms rankArchTorusShift
end
end Q484.HeightGrid
