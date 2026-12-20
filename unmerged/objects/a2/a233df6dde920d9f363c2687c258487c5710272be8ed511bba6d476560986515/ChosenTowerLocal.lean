import Q484.HeightFull.ChosenTowerLiftReady
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
def chosenTowerLocal {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F) : Prop :=
    let β := fun _ : PsiAxis I => lab
    let coord := fun _ : PsiAxis I => coordinates
    let B₀ := fun _ : PsiAxis I => B
    let root := fun a => ((roots a).val.toMul : F)
    let g₂ := fun _ : PsiAxis I => g
    let S := fun _ : I => series
    ∀ goal : Prop, (
    ∀ {G₀ : Type} [AddCommGroup G₀] (gamma : PairIndex I → K)
    (hg : ∀ j, ‖gamma j‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R Q : G₀) (hQ : N • Q = n • R)
    (basis : killedBy N G₀ ≃+ TorsionCoords I N)
    {H : I → Type} [∀ i, AddCommGroup (H i)] (proj : ∀ i, G₀ →+ H i) (ι : ∀ i : I, B₀ (.inl i) →+ H i)
    (ht : ∀ (a : (I → ZMod N × ZMod N) × (PairIndex I → ZMod N)) (i : I), proj i (basis.symm a).val = ι i ((β (.inl i)).symm (a.1 i)).val)
    (hinj : ∀ i : I, Function.Injective (fun z : killedBy N (B₀ (.inl i)) => ι i z.val)) (hcard : 4 < N * N)
    (hR : ∀ i, proj i R = 0)
    (rho : PairIndex I → G₀ → F) (valH : PairIndex I → G₀ → K)
    (laws : ∀ j,
      (∀ u, proj j.val.1 u ≠ 0 → σ (rho j u) / valH j u ≠ 0) ∧
      (∀ u t, proj j.val.1 u ≠ 0 → proj j.val.1 t ≠ 0 → proj j.val.1 (u+t) ≠ 0 →
        σ (rho j (u+t)) / valH j (u+t) = σ (rho j u) / valH j u * (σ (rho j t) / valH j t)) ∧
      ∃ u, proj j.val.1 u ≠ 0 ∧ σ (rho j (R+u)) / valH j (R+u) =
        NormedSpace.exp (gamma j) * (σ (rho j u) / valH j u))
    (axlaw : ∀ b j a, rho j (a+(basis.symm (0,b)).val) = rho j a * ((roots (b j)).val.toMul : F))
    (invariant : ∀ b j a, proj j.val.1 a ≠ 0 → valH j ((basis.symm (0,b)).val+a) = valH j a)
    (rr : (I → ZMod N × ZMod N)) (hq : ∀ i, proj i Q = ι i ((β (.inl i)).symm (rr i)).val)
    (hgamma : ∀ j, z (.inl (.inr j)) = gamma j)
    (nz : ∀ y₀ : Multiplicative (Fin d → ZMod N), ok y₀.toAdd → ∀ j : PairIndex I,
      proj j.val.1 (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) ≠ 0),
    (∀ a j s, tor a j s = let y := rho j (orbitMarkedPoint Q basis (a ∘ e.symm))
      if s then y else y⁻¹) →
    (∀ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
    (∀ y₀, (columnSplit I N ((shift y₀).toAdd ∘ e.symm)).1.1 = (columnSplit I N (y₀.toAdd ∘ e.symm)).1.1) →
    (∀ y₀ i, proj i (orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)) =
      ι i (chosenManyGeneratorBase β ((shift y₀).toAdd ∘ e.symm) (.inl i))) →
    (∀ (y₀ : Multiplicative (Fin d → ZMod N)), ok y₀.toAdd →
    let w := shift y₀
    let x := chosenManyGeneratorPoint e β coord root w
    let point := orbitMarkedPoint Q basis (y₀.toAdd ∘ e.symm)
    let ρ := fun j => rho j point
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let u := values y₀.toAdd
    ∃ (y : I → Fin 3 → K) (X₀ Y₀ b : I → ℕ → K) (Ds : I → PowerSeries K),
    (∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    ∧ (∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    ∧ (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    ∧ (∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    ∧ (∀ i r, y i r = σ (u i r))
    ∧ (∀ i, PowerSeries.map σ (S i) = scalarSeries (Ds i))

    ∧ (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)

    ∧ (∀ j, valH j point = hValue (initialH (Ds (row j)) (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ (g₂ (.inl (row j)))))
      (z (.inl (.inl (col j,0)))))
    ∧ (∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ (g₂ (.inl (row j))))) q 0
      let W := jetShift (initialY X Y B (σ (g₂ (.inl (row j))))) q 0
      Y^2 - 4*X^3 + 2*(σ (g₂ (.inl (row j)))/2)*X = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ (g₂ (.inl (row j))))) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a))))) →
    goal) → goal
end Q484.Signed.Direct
