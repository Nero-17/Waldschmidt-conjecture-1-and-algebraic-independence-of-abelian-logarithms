import Q484.MixedSlots.ThreeGridNode
import Q484.Crystal.ExceptionNeroSquareDDet
import Q484.MixedSlots.SupportedOneEquation
import Q484.Crystal.ExceptionNeroSquareTerminal
import Q484.Crystal.ExceptionNeroSquareUnits
import Q484.Crystal.ExceptionNeroSquareStart
import Q484.Crystal.ExceptionNeroSquareNodeDet
import Q484.Crystal.ExceptionNeroSquareZero
namespace Q484.Crystal
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
def neroSquareNodeAvailable {d₀ p b d : ℕ} (K : Type) [Field K] [NumberField K]
    {F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀]
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin 5) ℚ))
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin 3 × Fin 5) F₀))
    (h : (Fin 2 → Fin d₀) → ℂ) (initial : Set ((Fin 2 → Fin d₀) → ℤ))
    (e : Fin 2 → Fin d₀) (e₀ : (Fin 2 → Fin d₀) → F₀) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (τ : F₀ →+* L₀) (Γ : Fin 3 × Fin 5 → L₀) (imag : F₀)
    (ef power : ℕ) (K₁ C₁ u T₁ A₁ C₂ : ℝ)
    [Fact p.Prime] (v₀ : Ideal (𝓞 F₀)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})] : Prop :=
    let c₁ := ((2*(2+65):ℕ):ℝ)
    let z := max (10*c₁) (u+3)
    let E₁ := 2*(2*(z+1)+1)
    ∀ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (Fin 5) ℤ)), 0 < den →
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) →
    ∀ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop →
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop →
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial 2 p b d r (j r) (q r) (pool r (j r))) →
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem h
        initial d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) →
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) →
    ∀ result : Prop, (
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin 2 → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin 2 → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin 2 → (Fin d₀)) → ZMod p.val))),
      (∀ u : Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix 2 M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^2
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin 2 → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel 2 (g γ) v) =
              ρ r l γ (residueMap (Fin 2 → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup e (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          SlotShiftAt K (E r) 2 d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S g h ∨
          SlotShiftAt K (E r) 2 d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ (u+1) T₁ A₁ C₂ S (fun γ => g γ⁻¹) h) →
    let m := fun r => sampledIndex (F r) (P r) (q r)
    (∀ A : (Fin 2 → Fin d₀) → MvPolynomial (Fin 3 × Fin 5) F₀,
      (fun w => eval₂Hom τ Γ (A w)) = (τ ∘ e₀) →
      (∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin 2 → Fin d₀) → ZMod ((m r)^2)), S.index = m r ∧
          (∀ [NeZero ((m r)^2)] [Fintype S],
            sampledBounds h (m r) 2 ((m r)^2) S) ∧
          GridTest 2 K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) B t S) →
      ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂+3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
      ∀ t : ℝ, ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin 2 → Fin d₀) → ZMod ((m r)^2)), S.index = m r ∧
          (∀ [NeZero ((m r)^2)] [Fintype S],
            sampledBounds h (m r) 2 ((m r)^2) S) ∧
          GridTest 2 K₀ (algebraMap F₀ ℂ) D A (m r) (Q484.Scales.degree b r (j r)) 3 t S ∧
          ¬ NodeGrid F₀ m (fun r => Q484.Scales.degree b r (j r)) 2 d₀ p ef₂
            E₀ K₂ C₀ accuracy (Fin 3 × Fin 5) e₀ A b₀ cGrid 2 u₂ T₂ A₂ C₃ r
            K₀ D S τ Γ v₀) → result) → result
set_option Elab.async false in
theorem threeGridSquare {d₀ : ℕ}
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (hproj : ∀ i j, P i * E j = if i = j then 1 else 0)
    (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ) (hr : ∀ i, (R i).det ≠ 0)
    (tag : Fin d₀ → Fin 3)
    (block : ∀ i j, tag j ≠ i → ∀ l, (E i * R i) j l = 0)
    (x : Fin 2 → ℂ) (hx : x ≠ 0)
    {p b d : ℕ} (hd : d = Fintype.card (Fin 2 → Fin d₀))
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^2 * 2) {K : Type} [Field K] [NumberField K]
    {F₀ L₀ : Type} [Field F₀] [NumberField F₀] [Algebra F₀ ℂ] [Field L₀]
    (D : Matrix (Fin d₀) (Fin d₀) ℂ) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U)
    (c : Matrix (Fin 2) (Fin 2) ℚ)
    (hc : ∀ i j, (c i j : ℂ) = B.det^2 *
      (B⁻¹ 0 i * B⁻¹ 1 j + B⁻¹ 1 i * B⁻¹ 0 j))
    (a b' : ℂ) (hB : B.det ≠ 0) (hU : U = B * !![a,0;0,b']) (hn : U.det ≠ 0)
    (α : Fin 3 → F₀) (V : Fin 3 → Fin d₀ → F₀) (v : Fin 3 → Fin 2 → F₀)
    (ha : LinearIndependent ℚ (algebraMap F₀ ℂ ∘ α)) (hv : ∀ i, v i ≠ 0)
    (hV : ∀ i, algebraMap F₀ ℂ ∘ V i =
      ((E i).map (Rat.castHom ℂ)).mulVec (algebraMap F₀ ℂ ∘ v i))
    (e₀ : (Fin 2 → Fin d₀) → F₀)
    (he₀ : ∀ w, e₀ w = ∑ i, α i * (V i (w 0) * V i (w 1)))
    (τ : F₀ →+* L₀) (Γ : Fin 3 × Fin 5 → L₀)
    (imag : F₀) (himag : imag^2 = -1)
    (ef : ℕ) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (K₁ C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 45 ≤ u)
    (hfull : (∑ i, E i * P i) = 1)
    (v₀ : Ideal (𝓞 F₀)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (available :
    letI : Fact p.Prime := ⟨hprime⟩

    let T := neroSquareT (fun i => E i * R i) (fun i => (R i)⁻¹ * P i)
    let K₀ := neroSquareNode F₀ E P
    let h := neroSquareH (fun i => E i * R i) (algebraMap F₀ ℂ ∘ α) x
    let initial := neroSquareInitial tag
    ∀ e : Fin 2 → Fin d₀, h e ≠ 0 →
    neroSquareNodeAvailable (p:=p) (b:=b) (d:=d) K pool T K₀ h initial e e₀ D τ Γ imag ef power K₁ C₁ u T₁ A₁ C₂ v₀) :
    eval₂Hom τ Γ (neroSquarePolynomial α v) ≠ 0 := by
  let J := fun i => E i * R i
  let Q := fun i => (R i)⁻¹ * P i
  have hq := exceptionNeroSquareRebaseProj E R P hr hproj
  have hα := ha.ne_zero 0
  have nz : α 0 ≠ 0 := by intro h; exact hα (by simp [h])
  have col : ((J 0).map (Rat.castHom ℂ)).mulVec x ≠ 0 := by
    intro h
    have e := congrArg (fun y => ((Q 0).map (Rat.castHom ℂ)).mulVec y) h
    change ((Q 0).map (Rat.castHom ℂ)).mulVec (((J 0).map (Rat.castHom ℂ)).mulVec x) = _ at e
    have one : Q 0 * J 0 = 1 := by simpa [Q,J] using hq 0 0
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, one] at e
    exact hx (by simpa using e)
  obtain ⟨hz,e,he⟩ := exceptionNeroSquareStart tag J (algebraMap F₀ ℂ ∘ α) x block 0 hα col
  obtain ⟨hl,units,alg⟩ := exceptionNeroSquareUnits (neroSquareT J Q) J (algebraMap F₀ ℂ ∘ α) ha
    (fun i => IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ F₀ ℂ)
      (Algebra.IsAlgebraic.isAlgebraic (α i))) x hx (exceptionNeroSquareAct J Q hq)
  obtain ⟨hf,hβ,read,⟨z₁,z₂,hi⟩,hs⟩ := exceptionNeroSquareTerminal E P hproj R hr
    (algebraMap F₀ ℂ) D U B hD c hc a b' hB hU hn α V v nz hv hV e₀ he₀
  letI : Fact p.Prime := ⟨hprime⟩
  have hd₀ : 0 < d₀ := Fin.pos (e 0)
  have hb : 0 < b := by rw [hbdef]; positivity
  exact threeGridNode (K:=K)
    1 (neroSquareT J Q) (neroSquareH J (algebraMap F₀ ℂ ∘ α) x)
    (exceptionNeroSquareDet J Q) e (neroSquareInitial tag) (exceptionNeroSquareBound tag)
    hz hd he hprime pool hδ hδ1 hp hbdef (neroSquareNode F₀ E P) e₀ D
    (neroSquarePolynomial α v) hf (neroSquareFunctional (∑ i, P i) c) (2*B.det*U.det) hβ read z₁ z₂ hi
    (slotExactSpan (p:=p) (d:=d) (Λ:=Fin 3) (M:=fun _ => Fin 3) (C:=fun _ => Unit)
      2 (neroSquareT J Q) (neroSquareH J (algebraMap F₀ ℂ ∘ α) x) e (neroSquareInitial tag)
      pool hb (neroSquareBasis J) (fun _ i _ => algebraMap F₀ ℂ (α i)) hl units alg
      (slotPolynomialSample 2 (neroSquareNode F₀ E P) e₀ (algebraMap F₀ ℂ) D) hs)
    τ Γ (exceptionNeroSquareNodeDet E P hproj τ Γ) imag himag (by decide)
    ef flux seed power K₁ C₁ hC₁ u T₁ A₁ C₂ hT₁ hu
    (exceptionNeroSquareDDet E P D U hD hn hfull)
    (exceptionNeroSquareNodeDet E P hproj (algebraMap F₀ ℂ)) v₀ (available e he)

#print axioms threeGridSquare
end Q484.Crystal


