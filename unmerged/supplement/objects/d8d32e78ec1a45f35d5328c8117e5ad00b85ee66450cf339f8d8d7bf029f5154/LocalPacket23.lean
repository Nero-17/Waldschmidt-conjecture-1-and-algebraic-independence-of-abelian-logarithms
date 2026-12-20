import Q484.Crystal.ExceptionNeroFirstDataFromClosure23
import Q484.Crystal.LocalReceive23
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression

open Q484.MixedSlots Q484.Main Q484.Readout Q484.OneEquation Q484.Scales Filter MvPolynomial
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


open Q484.Division NumberField IsDedekindDomain
def localMarkedBudget23 {F K : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [NormedField K] [IsUltrametricDist K] {m : ℕ} (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (δ : ℂ) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K)
    (h3 : ‖((3 : ℕ) : K)‖ = ((3 : ℕ) : ℝ)⁻¹) : Prop :=
  ∀ (k : ℕ), 2 ≤ k+1 →
    ∀ (J : Type) [Fintype J] [DecidableEq J] (word : J → Fin (k+1) → Fin m × Fin 4),
      let w := doubleWord word
      let first : Fin (k+1) := 0
      let e := Fintype.equivFin (Coord (Fin m) (Bool × J))
      (∃ d : Fin m → ℕ, (∀ i, 0 < d i) ∧ ∀ j i, Fintype.card {t // (w j t).1 = i} = 4*d i) →
      ∀ (E : IntermediateField F ℂ) [NumberField E] (τ : E →+* K),
      (∀ z, τ (algebraMap F E z) = σ z) → (∃ i : E, i^2 = -1) →
      let τ₀ := fixedUniqueClosureMap τ
      ∀ (Γ₀ : Label (Fin m) (Bool × J) × Fin 5 → fixedUniqueClosure τ),
      (∀ l, fiveShears (fun i => (fixedUniqueClosure τ).subtype (Γ₀ (l,i))) =
        V (original w first l)) →
      (∀ l l', V (original w first l) = V (original w first l') →
        ∀ i, Γ₀ (l,i) = Γ₀ (l',i)) →
      let v₀ := markedPlace τ
      letI : v₀.IsMaximal := markedPlace_isMaximal τ (by decide : Nat.Prime 3) h3
      letI : v₀.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
        markedPlace_liesOver τ (by decide : Nat.Prime 3) h3
      (∀ (L : Type) [Field L] [NumberField L] [Algebra E L],
        ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField L 3 v₀ v,
          ∀ v x, ρ v (fixedUniqueClosureMap τ x) =
            algebraMap L (receiveField L 3 v₀ v) (algebraMap E L x)) →
      ∀ (u : (Bool × J) × (Fin (k+1) → Fin 2) → E),
      letI : DecidableEq (Bool × J) := Classical.typeDecidableEq _
      let d₀ := Fintype.card (Coord (Fin m) (Bool × J))
      let θ := Fin m × Fin 5
      let ι := Label (Fin m) (Bool × J) × Fin 5
      let T := sourceT w first e B
      let initial := firstInitialRows w first e
      let K₀ := receivePolynomial e (receiveShears E)
      let e₀ := firstA w first (fun l => (A l).map (algebraMap F E)) e u
      let D := receiveMatrix e δ (fun _ => δ • Ω₀⁻¹)
      let h := (Q484.Tensor.tensorMatrix (k+1) (physical w first (fun l => δ • (Ω' l)⁻¹) e)).mulVec
        (algebraMap E ℂ ∘ e₀)
      let b := 100 * d₀^(k+1) * (k+1)
      let d := Fintype.card (Fin (k+1) → Fin d₀)
      let pool := fun r j => primeWindowSet (window b r j)
      ∀ mark, h mark ≠ 0 →
          ∃ (ef power : ℕ) (K₁ C₁ budget T₁ A₁ C₂ : ℝ),
          0 ≤ C₁ ∧ 49 ≤ T₁ ∧ 45 ≤ budget ∧
          ((∀ (M Z : ℕ → ℕ) (ef₂ : ℕ) (E₀ K₂ C₀ accuracy : ℝ)
            (tensor : (Fin (k+1) → Fin d₀) → MvPolynomial ι E)
            (b₀ cGrid u₂ T₂ A₂ C₃ : ℝ) (i₀ : ℕ)
            (S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod (M i₀^(k+1)))),
            ThreeGridFirstReadN6 E w first e A u δ (fun _ => Ω₀) M Z ef₂ E₀ K₂ C₀ accuracy
              tensor b₀ cGrid u₂ T₂ A₂ C₃ i₀ S τ₀ Γ₀ v₀) →
          let c₁ := ((2*(k+1+65):ℕ):ℝ)
          let z := max (10*c₁) (budget+3)
          let E₁ := 2*(2*(z+1)+1)
          ∀ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den →
            (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) →
          ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
            Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
            (∀ᶠ r in atTop, Q484.General.DenseSelectedAt mark h initial (k+1) 3 b d r (j r) (q r) (pool r (j r))) →
            PaperScale (fun r => sampledIndex (Q484.General.stageSystem h
              initial d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
              (fun r => degree b r (j r)) →
            ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
              (fun r => Real.log (degree b r (j r) : ℝ))) →
          ∀ result : Prop, (
          ∀ {Tower : ℕ → Type} [∀ r, Field (Tower r)] [∀ r, NumberField (Tower r)]
          [∀ r, Algebra ↥E (Tower r)] [∀ r, IsScalarTower ℚ ↥E (Tower r)]
          [∀ r, FiniteDimensional ↥E (Tower r)] [∀ r, IsGalois ↥E (Tower r)]
          [∀ r, Fintype (Tower r ≃ₐ[↥E] Tower r)],
          let P := fun r => pool r (j r)
      
          let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
      
          let m := fun r => sampledIndex (F r) (P r) (q r)
          let N := fun r => (m r)^(k+1)
          ∀ (U : ∀ r, (Tower r ≃ₐ[↥E] Tower r) →* (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ),
          let ρ := fun r (l : ↥(P r)) => if hl : l.val ∣ N r then threeShiftRho (U r) hl (k+1) else 1;
            (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
              ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
              ∃ (g : (Tower r ≃ₐ[↥E] Tower r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
                (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
                ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
            (∃ c₀ : ℕ, 0 < c₀ ∧ ∀ᶠ r in atTop, ∀ [NeZero (N r)],
              ThreeModelAt ↥E (Tower r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
                ef power c₀ E₁ K₁ C₁ budget T₁ A₁ C₂ ⊥ (fun γ => U r γ) h ∨
              ThreeModelAt ↥E (Tower r) (k+1) d₀ (m r) (degree b r (j r):ℝ)
                ef power c₀ E₁ K₁ C₁ budget T₁ A₁ C₂ ⊥ (fun γ => U r γ⁻¹) h) →
          (∀ A : (Fin (k+1) → Fin d₀) → MvPolynomial ι ↥E,
            (fun w => eval₂Hom τ₀ Γ₀ (A w)) = (τ₀ ∘ e₀) →
            (∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ 3 ∣ m r ∧
              ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
                (∀ [NeZero ((m r)^(k+1))] [Fintype S],
                  sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
                GridTest (k+1) K₀ (algebraMap ↥E ℂ) D A (m r) (Q484.Scales.degree b r (j r)) B t S) →
            ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
            0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
            ∀ accuracy : ℝ, 0 < accuracy →
            ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
            2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
            ∀ t : ℝ, ∃ᶠ r in atTop, ¬ 3 ∣ m r ∧
              ∃ S : AddSubgroup ((Fin (k+1) → Fin d₀) → ZMod ((m r)^(k+1))), S.index = m r ∧
                (∀ [NeZero ((m r)^(k+1))] [Fintype S],
                  sampledBounds h (m r) (k+1) ((m r)^(k+1)) S) ∧
                GridTest (k+1) K₀ (algebraMap ↥E ℂ) D A (m r) (Q484.Scales.degree b r (j r)) 3 t S ∧
                ¬ NodeGrid ↥E m (fun r => Q484.Scales.degree b r (j r)) (k+1) d₀ 3 ef₂
                  E₀ K₂ C₀ accuracy ι e₀ A b₀ cGrid (k+1) u₂ T₂ A₂ C₃ r
                  K₀ D S τ₀ Γ₀ v₀) → result) → result)

theorem localPacket23 {F K : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [NormedField K] [IsUltrametricDist K] {m : ℕ} (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (δ : ℂ) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K)
    (h3 : ‖((3 : ℕ) : K)‖ = ((3 : ℕ) : ℝ)⁻¹)
    (budget : localMarkedBudget23 V δ Ω' Ω₀ A B σ h3) :
    firstClosurePacket23 V δ Ω' Ω₀ A B σ := by
  intro k hk J _ _ word w first e count E _ τ ext root τ₀ Γ₀ hΓ he
  let v₀ := markedPlace τ
  letI : v₀.IsMaximal := markedPlace_isMaximal τ (by decide : Nat.Prime 3) h3
  letI : v₀.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
    markedPlace_liesOver τ (by decide : Nat.Prime 3) h3
  have lifts : ∀ (L : Type) [Field L] [NumberField L] [Algebra E L],
      ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField L 3 v₀ v,
        ∀ v x, ρ v (fixedUniqueClosureMap τ x) =
          algebraMap L (receiveField L 3 v₀ v) (algebraMap E L x) := by
    intro L _ _ _
    have lift : ∀ v, ∃ ρ : fixedUniqueClosure τ →+* receiveField L 3 v₀ v,
        ∀ x, ρ (fixedUniqueClosureMap τ x) =
          algebraMap L (receiveField L 3 v₀ v) (algebraMap E L x) :=
      localReceive23 L 3 τ h3
    exact Classical.axiomOfChoice lift
  intro u dec d₀ θ ι T initial K₀ e₀ D h b d pool mark hm
  refine ⟨v₀, inferInstance, inferInstance, ?_⟩
  exact budget k hk J word count E τ ext root Γ₀ hΓ he lifts u mark hm

#print axioms localPacket23
end Q484.Crystal.NeroFirstCopy
