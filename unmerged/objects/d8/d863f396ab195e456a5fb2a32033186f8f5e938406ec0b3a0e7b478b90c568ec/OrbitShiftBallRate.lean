import Q484.HeightFull.OrbitShiftBall
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

include row in
theorem orbitShiftBallLoci (ht : Function.Injective t) (x : Rows) (H : AddSubgroup B)
    (hN : ∀ z ∈ H, N • z = 0 → z = 0) (D : J → Finset B) (bad : Finset Rows)
    (cover : ∀ z ∈ bad, ∃ j, ∃ c ∈ D j, orbitShiftActual e Q basis β p t z j - c ∈ H) :
    ∃ loci : J → Finset A, (∑ j, (loci j).card) ≤ ∑ j, (D j).card ∧
      ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
        x+y ∈ bad → ∃ j, orbitShiftPair e j (x+y) ∈ loci j := by
  obtain ⟨poles,hp,hc⟩ := orbitShiftBallCover e Q basis β p t x H hN D bad cover
  have hcov : ∀ y : Rows, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad → ∃ j, orbitShiftPosition e Q β b p t x j (orbitShiftPair e j (x+y)) ∈ poles j := by
    intro y hy hz hb
    obtain ⟨j,hj⟩ := hc y hy hz hb
    exact ⟨j,by rw [orbitShiftPosition_eq e Q basis β b p t row x y hy]; exact hj⟩
  obtain ⟨loci,hl,ho⟩ := orbitShiftForbidden e bad x (orbitShiftPosition e Q β b p t x)
    (orbitShiftPosition_inj e Q β b p t ht x) poles hcov
  exact ⟨loci,hl.trans hp,ho⟩

include row in
theorem orbitShiftBallRate (ht : Function.Injective t) (H : AddSubgroup B)
    (hN : ∀ z ∈ H, N • z = 0 → z = 0) (D : J → Finset B) (bad : Finset Rows)
    {δ : ℝ} (hd : δ ≤ 1) (hn : (∑ j, (D j).card) ≤ N)
    (cover : ∀ z ∈ bad, ∃ j, ∃ c ∈ D j, orbitShiftActual e Q basis β p t z j - c ∈ H)
    (x : Rows) :
    (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad).card * ⌊(N:ℝ)^δ⌋₊ ≤
      Fintype.card (J → A) := by
  obtain ⟨loci,hl,hc⟩ := orbitShiftBallLoci e Q basis β b p t row ht x H hN D bad cover
  have hq : ⌊(N:ℝ)^δ⌋₊ ≤ N := by
    have h : (N:ℝ)^δ ≤ N := (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N from NeZero.pos N)) hd).trans_eq (Real.rpow_one _)
    simpa using Nat.floor_mono h
  exact orbitShiftRate e bad x _ loci (by rw [pow_two]; exact Nat.mul_le_mul (hl.trans hn) hq)
    (fun a => hc _ (by simp [orbitShiftRow]) (by simp [orbitShiftRow]))

end
#print axioms orbitShiftBallRate
#print axioms orbitShiftBallLoci
end Q484.Height

