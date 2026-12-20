import Q484.HeightComplex.RankJetActual
namespace Q484.HeightGrid
open Q484.Upper Q484.Crystal Q484.Height Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
open Q484.HeightDisk Q484.Signed.Direct
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency true
variable {I B F K G : Type} [LinearOrder I] [AddCommGroup B] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup G]
    {d N : ℕ} [NeZero N] (e : Fin d ≃ Col I (PairIndex I))
    (β : killedBy N B ≃+ ZMod N × ZMod N) (coord : B → Fin 3 → F)
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))
local notation "J" => PairIndex I
local notation "Row" => (I → ZMod N × ZMod N)
local notation "Cent" => (PairIndex I → ZMod N)
local notation "OrbitY" => Multiplicative (Fin d → ZMod N)

theorem rankArchTorusJetMany (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hpN : ¬ p ∣ N) (n : ℕ) (gamma : J → K)
    (hg : ∀ j : J, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G) (hQ : N • Q = n • R)
    (basis : killedBy N G ≃+ TorsionCoords I N)
    {H : Type} [AddCommGroup H] (row : I → G →+ H) (ι : B →+ H)
    (ht : ∀ (a : Row × Cent) (i : I), row i (basis.symm a).val = ι (β.symm (a.1 i)).val)
    (hinj : Function.Injective (fun z : killedBy N B => ι z.val)) (hN : 4 < N * N)
    (hR : ∀ i, row i R = 0)
    (ρ : J → G → F) (V : J → G → K)
    (laws : ∀ j : J,
      (∀ u, row j.val.1 u ≠ 0 → σ (ρ j u) / V j u ≠ 0) ∧
      (∀ u t, row j.val.1 u ≠ 0 → row j.val.1 t ≠ 0 → row j.val.1 (u+t) ≠ 0 →
        σ (ρ j (u+t)) / V j (u+t) = σ (ρ j u) / V j u * (σ (ρ j t) / V j t)) ∧
      ∃ u, row j.val.1 u ≠ 0 ∧ σ (ρ j (R+u)) / V j (R+u) =
        NormedSpace.exp (gamma j) * (σ (ρ j u) / V j u))
    (axis : ∀ b j a, ρ j (a+(basis.symm (0,b)).val) = ρ j a * ((root (b j)).val.toMul : F))
    (invariant : ∀ b j a, row j.val.1 a ≠ 0 → V j ((basis.symm (0,b)).val+a) = V j a)
    (r : Row) (hq : ∀ i, row i Q = ι (β.symm (r i)).val) :
    ∃ (c : Cent) (f : Row → Cent),
    let shift := rankArchShift e r c (fun _ a _ => f a)
    (∀ (y : OrbitY) (i : I), row i (orbitMarkedPoint Q basis (y.toAdd ∘ e.symm)) =
      ι (chosenGeneratorBase β ((shift y).toAdd ∘ e.symm) (.inl i))) ∧

    ∀ (a : OrbitY),
    let x := chosenGeneratorPoint e β coord (fun v => ((root v).val.toMul : F)) (shift a)
    let g := orbitMarkedPoint Q basis (a.toAdd ∘ e.symm)
    ∀ (g₂ : I ⊕ (Fin 2 ⊕ Fin 2) → F) (z : MarkParam I J → K) (c t : I → F)
      (S : I → PowerSeries F) (D : I → PowerSeries K) (y : I → Fin 3 → K)
      (hz : ∀ j : J, z (.inl (.inr j)) = gamma j) (hn : ∀ j : J, row j.val.1 g ≠ 0),
    ∀ (hs : ∀ i, PowerSeries.map σ (S i) = scalarSeries (D i))
    (hg₂ : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3)
    (bounds : ∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)
    
    (hv : ∀ j : J, V j g = hValue (initialH (D (j.val.1)) (y (j.val.1) 0) (y (j.val.1) 1) (y (j.val.1) 2) (σ (g₂ (.inl (j.val.1)))))
      (z (.inl (.inl (j.val.2,0)))))
    (chord : ∀ j : J,
      let a := (σ (c (j.val.2)))⁻¹
      let v := σ (t (j.val.2))
      let q := z (.inl (.inl (j.val.2,0)))
      let X := y (j.val.1) 0
      let Y := y (j.val.1) 1
      let B := y (j.val.1) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (j.val.1))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (j.val.1))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (j.val.1))))) q 0 0 = B - z (.inr (j.val.2)) - (Y-v)/(2*(X-a))),
    ∀ j : J,
      let a := (σ (c (j.val.2)))⁻¹
      let v := σ (t (j.val.2))
      let q := z (.inl (.inl (j.val.2,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (j.val.1)))) ∧ y (j.val.1) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (j.val.1)))/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (j.val.1)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j g) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (j.val.2)) - l := by

  obtain ⟨c₀,f,hrow,htor⟩ := rankArchTorusJoint e β coord σ root p hpN n gamma hg R Q hQ basis
    row ι ht hinj hN hR ρ V laws axis invariant r hq
  refine ⟨c₀,f,hrow,?_⟩
  intro a x g g₂ z c t S D y hz hn hs hg₂ bounds hv chord
  refine rankJetManyActual p x σ n g₂ z c t (fun j : PairIndex I => j.val.1)
    (fun j => j.val.2) S D y (fun j => ρ j g) hs hg₂ bounds (fun j => V j g) hv ?_ chord
  intro j
  rw [hz]
  exact htor a j (hn j)
#print axioms rankArchTorusJetMany
end
end Q484.HeightGrid

