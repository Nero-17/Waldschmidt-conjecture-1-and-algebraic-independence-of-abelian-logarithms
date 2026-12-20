import Q484.Crystal.LocalWindowReceive23
import Q484.Crystal.LocalGammaCompat23

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.OneEquation Q484.NodeVary Q484.General Q484.Upper
open Q484.Readout Q484.MovingCompare Q484.Scales Q484.Stopping Q484.Main Q484.Criterion
open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid
open Q484.Smooth Q484.Corners Q484.Compression Q484.Division NumberField IsDedekindDomain
open scoped Classical NumberField

theorem localWindowGamma23 {F E K : Type} [Field F] [Field E] [NumberField E]
    [NormedField K] [IsUltrametricDist K]
    {m k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (f : F →+* E) (σ : F →+* K) (τ : E →+* K) (h : σ = τ.comp f)
    (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (word : J → Fin (k+1) → Fin m × Fin 4)
    (det : ∀ a, (V a).det = 1)
    (small : ∀ a r c, V a r c ∈ fixedUniqueClosure σ)
    (hπ : ‖((3 : ℕ) : K)‖ = ((3 : ℕ) : ℝ)⁻¹) :
    let w := doubleWord word
    let first : Fin (k+1) := 0
    let v₀ := markedPlace τ
    letI : v₀.IsMaximal := markedPlace_isMaximal τ (by decide : Nat.Prime 3) hπ
    letI : v₀.LiesOver (Ideal.span {((3 : ℕ) : ℤ)}) :=
      markedPlace_liesOver τ (by decide : Nat.Prime 3) hπ
    ∃ Γ₀ : Label (Fin m) (Bool × J) × Fin 5 → fixedUniqueClosure τ,
      (fixedUniqueClosure τ).subtype.comp (fixedUniqueClosureMap τ) = τ ∧
      (∀ l, fiveShears (fun i => (fixedUniqueClosure τ).subtype (Γ₀ (l,i))) =
        V (original w first l)) ∧
      (∀ l l', V (original w first l) = V (original w first l') →
        ∀ i, Γ₀ (l,i) = Γ₀ (l',i)) ∧
      ∀ (T : Type) [Field T] [NumberField T] [Algebra E T],
      ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField T 3 v₀ v,
        (∀ v x, ρ v (fixedUniqueClosureMap τ x) =
          algebraMap T (receiveField T 3 v₀ v) (algebraMap E T x)) ∧
        (∀ v l l', V (original w first l) = V (original w first l') →
          ∀ i, ρ v (Γ₀ (l,i)) = ρ v (Γ₀ (l',i))) ∧
        ∀ v, let e := Fintype.equivFin (Coord (Fin m) (Bool × J))
             receiveMatrix e 1 (fun l => fiveShears (fun i => ρ v (Γ₀ (l,i)))) =
               (receiveMatrix e 1 (fun l => fiveShears (fun i => Γ₀ (l,i)))).map (ρ v) := by
  letI := markedPlace_isMaximal τ (by decide : Nat.Prime 3) hπ
  letI := markedPlace_liesOver τ (by decide : Nat.Prime 3) hπ
  obtain ⟨Γ₀, ht, hs, he, _⟩ := localWindowReceive23 f σ τ h V word det small hπ
  refine ⟨Γ₀, ht, hs, he, ?_⟩
  intro T _ _ _
  let e := Fintype.equivFin (Coord (Fin m) (Bool × J))
  let same := fun l l' : Label (Fin m) (Bool × J) =>
    V (original (doubleWord word) (0 : Fin (k+1)) l) =
    V (original (doubleWord word) (0 : Fin (k+1)) l')
  have lift := localGammaCompat23 T 3 τ hπ e Γ₀ same he
  refine ⟨fun v => Classical.choose (lift v), ?_, ?_, ?_⟩
  · exact fun v => (Classical.choose_spec (lift v)).1
  · exact fun v => (Classical.choose_spec (lift v)).2.1
  · exact fun v => (Classical.choose_spec (lift v)).2.2

#print axioms localWindowGamma23
end Q484.Crystal.NeroFirstCopy
