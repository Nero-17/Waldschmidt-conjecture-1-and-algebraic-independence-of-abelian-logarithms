import U30_empty
import JATGAppNonempty
namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem u30_alphabet {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (price : Set X → ℝ)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (full : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → X), Function.Injective p →
      cost S p (fun i => i ∈ (Set.univ : Set S) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = price (Set.range p))
    (insertTrivial : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      ∀ I : Set S, I.Nonempty → cost S p (fun i => i ∈ I → Fin 2)
        (Scalar.fullDiagonal I (Fin 2)) =
        cost I (fun i : I => p i.val) (fun i => i ∈ (Set.univ : Set I) → Fin 2)
          (Scalar.fullDiagonal Set.univ (Fin 2)))
    (wire : ∀ a b : X, a ≠ b →
      cost (Fin 2) ![a,b] (fun i => i ∈ (Set.univ : Set (Fin 2)) → Fin 2)
        (Scalar.fullDiagonal Set.univ (Fin 2)) = dist a b)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] [Nonempty S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) 
    (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (I : Set S) (D : Type) [Fintype D] [Nonempty D] :
    let value := cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D)
    value = δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2) ∧
      (Fintype.card D = 1 → value = 0) ∧ (Subsingleton S → value = 0) := by
  intro value
  have hv : value = δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2) := by
    simpa [value] using (atgNonemptySites1547 f iso price cost full insertTrivial wire
      collapse systems).2 S p hp Unit (fun _ => I) (fun _ => D)
  refine ⟨hv,?_,?_⟩
  · intro h
    simp [hv,h]
  · intro h
    letI := h
    apply collapse S (f ∘ p)
    intro hz
    let a := Classical.choice (inferInstance : Nonempty D)
    have one : Scalar.fullDiagonal (𝕜 := 𝕜) I D (fun _ _ => a) = 1 :=
      if_pos ⟨a, fun _ _ => rfl⟩
    exact one_ne_zero (one.symm.trans (congrFun hz (fun _ _ => a)))
end
end Q484.Perimeter
