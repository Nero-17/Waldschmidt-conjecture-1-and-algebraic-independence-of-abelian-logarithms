import JATGAppHull

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

/-- ATG §3.2. The data used on an injectively placed finite family.
The insertion identity is needed only for a binary diagonal. -/
theorem atgAllSupports1513 {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      0 < price (Set.range p) ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = price (Set.range p) * (Real.log (Q.value D V) / Real.log 2)) 
    (S : Type) [Fintype S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (J : Type) [Fintype J] (I : J → Set S)
    (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    (∑ j, cost S (f ∘ p) (fun i => i ∈ I j → D j) (Scalar.fullDiagonal (I j) (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) := by
  obtain ⟨_, alph⟩ := atgPlaneField1500 f iso price cost full insertTrivial wire collapse systems
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : (I j).Nonempty
  · exact alph S p hp (I j) hi (D j)
  have he : I j = ∅ := Set.not_nonempty_iff_eq_empty.mp hi
  have hz : δ (p '' I j) = 0 := by simp [he, δ, width]
  rw [hz, zero_mul]
  have hd : Scalar.fullDiagonal (𝕜 := 𝕜) (I j) (D j) = fun _ => 1 := by
    funext x
    exact if_pos ⟨Classical.choice (inferInstance : Nonempty (D j)),
      fun i h => (hi ⟨i,h⟩).elim⟩
  rw [hd]
  have hn : (fun _ : ∀ i, i ∈ I j → D j => (1 : 𝕜)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h (fun i h => (hi ⟨i,h⟩).elim))
  rcases subsingleton_or_nontrivial S with hs | hs
  · letI := hs
    exact collapse S (f ∘ p) _ _ hn
  · letI := hs
    have hf := planeInjection1444 dist dist_self f iso
    have hinj := hf.comp hp
    obtain ⟨a,b,hab⟩ := exists_pair_ne S
    obtain ⟨_,Q,hQ⟩ := systems S (f ∘ p) hinj ⟨a,b,dist_pos.mpr (hinj.ne hab)⟩
    have hv : Q.value (fun i => i ∈ I j → D j) (fun _ => 1) = 1 := by
      rw [← Q.unit (1 : 𝕜) one_ne_zero]
      apply le_antisymm
      · exact Q.pullback_le (D := fun i => i ∈ I j → D j) (E := fun _ => Unit)
          (fun _ _ => ()) (fun _ => 1)
      · exact Q.pullback_le (D := fun _ => Unit) (E := fun i => i ∈ I j → D j)
          (fun i _ h => (hi ⟨i,h⟩).elim) (fun _ => 1)
    rw [hQ _ _ hn, hv, Real.log_one, zero_div, mul_zero]

end
end Q484.Perimeter
