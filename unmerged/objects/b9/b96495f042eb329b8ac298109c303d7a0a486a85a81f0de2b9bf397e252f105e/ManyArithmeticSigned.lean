import Q484.JointCrystal.ManyArithmeticSample
import Q484.JointCrystal.ManyArithmeticScalarSlice
open Q484.TraceNext Q484.TraceFull Q484.Corners Q484.CompareFull Asymptotics
open Q484.SingleCrystal Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
set_option maxRecDepth 8192
namespace Q484.JointCrystal
open NumberField IsDedekindDomain Q484.CrystalFull Q484.Crystal Q484.Smooth Q484.Tensor Q484.Quant Q484.Scales Filter Q484.Readout Q484.Spectral Q484.Criterion Polynomial Real

set_option maxHeartbeats 6500000 in
theorem many_arithmetic_signed {m₀ D₀ : ℕ → ℕ} (scale : PaperScale m₀ D₀) {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k)
    (initial : ℕ → ℝ) (hi₀ : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k (m₀ i):ℝ)^(-c)))
    (gridExp a l e : ℕ) (S : Type) [Fintype S] [DecidableEq S] :
    ∀ᶠ n in atTop, let m := m₀ n; let U := auxU k m; let r := m^11
    let budget := (2:ℝ)^(-((U:ℝ)^390))
    ∀ {Γ : Type} {K F : Type}
      [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F] [FiniteDimensional K F] [Algebra K ℂ] [IsScalarTower ℚ K F]
      
      (ii : K) (hi : ii^2 = -1) [DecidablePred (pairedProlongation (F := F) K)]
      (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
      (place : Ideal (RingOfIntegers K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
      (N t h n₁ m₁ N₁ ℓ : ℕ),
    let bits := m₁*ℓ
    let width := Fintype.card (sliceData n₁ m₁ N₁ ℓ)
    let Rows := sliceWords m₁ ℓ × sliceEndpoint n₁ m₁ N₁ ℓ
    let Cols := sliceEndpoint n₁ m₁ N₁ ℓ

    ∀
      (hK : Module.finrank ℚ K ≤ m ^ a) (hN : N ≤ m ^ l) (hF : Module.finrank K F ≤ N ^ e)
      (hbits : bits ≤ U) (ht : t ≤ U^100) (hgrid : t*((0+1)*h)+1 ≤ m^gridExp)
      (geometry : (bits:ℝ) + logb 2 width ≤ (U:ℝ)/2),
    let V := Ideal (RingOfIntegers F)
    let G := S → Fin (t*((0+1)*h)+1)
    let places := primesOverFinset place (RingOfIntegers F)
    ∀ [Nonempty ↥places] {C₀ X₀ : Type} [Fintype C₀] [DecidableEq C₀] [Fintype X₀] [DecidableEq X₀]
      (w : ℕ) (slot : Option (Letter C₀) → S)
      (op : V → Fin bits × Bool → Matrix X₀ X₀ (MvPolynomial S F))
      (out : V → Matrix Cols X₀ F) (input : V → Matrix X₀ Cols F) (c₀ : V → F),
    let Z := fun v (x : G) => c₀ v • (sliceMatrix (op v) word
      (manyScalarPolynomial F C₀ S w slot • (out v).map MvPolynomial.C)
      ((input v).map MvPolynomial.C)).map (MvPolynomial.eval fun i => ((x i).val : F))
    let actual := fun v (x : G) => c₀ v • sliceMatrix
      (fun z => (op v z).map (MvPolynomial.eval fun i => ((x i).val : F))) word
      (((manyWordWeight (x ∘ slot) (fun _ : Fin (2*w) => (none,0,0))) : F) • out v) (input v)
    let read := fun a : Rows => fun b : Cols =>
      (ContinuousLinearMap.proj b : (Cols → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj a : (Rows → Cols → ℂ) →L[ℂ] (Cols → ℂ))
    let samples := fun v i (φ : F →ₐ[ℚ] ℂ) a b => φ (Z v i a b)
    let L := ↥places × G × (F →ₐ[K] ℂ)
    let J := (Fin t → Rows) × (Fin t → Cols)
    let Y := fun lift : V → G → F => ∑ v ∈ places, ∑ i, ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) K),
      τ (lift v i) • sampleTensorFrob read t (samples v i τ)
    ∀ (planar : PlanarInput Γ) (hs : 0 < bits) (hu : 40 ≤ (U:ℝ)) (hsU : (bits:ℝ) ≤ U)
      (hwidth : 0 < width) 
      (P E τ br cr : ℝ) (hp : (m:ℝ) ≤ P) (he : 0 ≤ E) (hτ : E+3 ≤ τ)
      (hcost : br+cr+2 ≤ E) (hprice : P*smoothR m^(br+cr+2) ≤ (m:ℝ)^12),
    let B := (2:ℝ)^(P*smoothR m^E)
    let price := (2:ℝ)^(P*smoothR m^(br+cr+2))
    let cap := (2:ℝ)^((m:ℝ)^12)
    let ε := (2:ℝ)^(-(P*smoothR m^τ))
    ∀
      (size : ∀ j : L, ∀ a b, ‖j.2.2 (actual j.1.val j.2.1 a b)‖ ≤ B)
      {E' : ℝ} {target : Option ℝ} {power : ℕ} {loss side fee : ℝ}
      {sub : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ : Type} {ψ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      (loc : Q484.CompareFull.Split.LocalizedLetters (D₀ n:ℝ) E' target power loss side fee sub g direction ψ I letters n₁ m₁ N₁ ℓ),
    let ρ := ⌊(Fintype.card I:ℝ)/stationWeight (smoothR m) (initial n)⌋₊
    ∀ (model : ∀ j : L, ∃ A rep : ℕ, physicalTileShape m (D₀ n:ℝ) d k A rep ∧
      RegisterModel (Fin n₁) (Fin rep) n₁ m₁ N₁ ℓ A r ρ cap cap ε
        (fun a b => j.2.2 (actual j.1.val j.2.1 a b)))
,
    let family := planar.stations hs hu hsU
    let legs := (sliceEntries n₁ m₁ N₁ ℓ t).trans (groupLegs bits width t)
    let system := imageSystem family.chain width t
    let value := fun z : J → ℝ => ⨆ b, family.scale * (log ((system b).value (siteBasis bits width t)
      (fun j => (z (legs.symm j) : ℂ))) / log 2)

    ∃ c aux : ℝ, 0 ≤ c ∧ 0 ≤ aux ∧
      c + aux ≤ (bits:ℝ) + log width / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (bits:ℝ) - 2*aux ∧
      let base := (t:ℝ) * ∑ i : Fin (bits+1), edgeExpense bits (stationAbscissa bits (U:ℝ)) (U:ℝ) c aux i.val
      0 ≤ base ∧ ∀ (lift : V → G → F), (∀ j : L, ‖j.2.2 (lift j.1.val j.2.1)‖ ≤ price) →
      ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ),
        let rounded := fun j => dyadicTrunc (support j) (coeff j) m
        ‖Y lift - traceVector rounded‖ ≤
          budget ∧
        Nonempty (ModelData J rounded (value rounded) base ((U:ℝ)^2)) := by
  filter_upwards [many_arithmetic_sample scale hk hd ha initial hi₀ gridExp a l e S] with n solve
  intro m U r budget Γ K F _ _ _ _ _ _ _ _ ii hi _ p _ _ place _ _ N t h n₁ m₁ N₁ ℓ
    bits width Rows Cols hK hN hF hbits ht hgrid geometry V G places _ C₀ X₀ _ _ _ _ w slot op out input c₀ Z actual read samples L J Y
    planar hs hu hsU hwidth P E τ br cr hp he hτ hcost hprice B price cap ε size
    E' target power loss side fee sub g direction Ξ ψ I _ _ letters loc ρ model
  have eq : actual = Z := by
    funext v x
    unfold actual Z
    rw [many_scalar_slice_grid]
  rw [eq] at size model
  exact solve ii hi p place N t h n₁ m₁ N₁ ℓ hK hN hF hbits ht hgrid geometry
    Z planar hs hu hsU hwidth P E τ br cr hp he hτ hcost hprice size loc model
end Q484.JointCrystal
#print axioms Q484.JointCrystal.many_arithmetic_signed

