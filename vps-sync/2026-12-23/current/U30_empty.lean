import U30_atg
import JATGAppAllSupports
namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem u30_empty {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
    (f : ℝ × ℝ → X) (iso : ∀ a b, dist (f a) (f b) = cartesianLength a b)
    (cost : ∀ (S : Type) [Fintype S] (p : S → X) (D : S → Type)
      [∀ i, Fintype (D i)], ((∀ i, D i) → 𝕜) → ℝ)
    (collapse : ∀ (S : Type) [Fintype S] [Subsingleton S] [Nonempty S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0)
    (systems : ∀ (S : Type) [Fintype S] (p : S → X), Function.Injective p →
      (∃ i j, 0 < dist (p i) (p j)) →
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2))
    (S : Type) [Fintype S] [Nonempty S] [DecidableEq S] (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (D : Type) [Fintype D] [Nonempty D] :
    Scalar.fullDiagonal (𝕜 := 𝕜) (∅ : Set S) D = (fun _ => 1) ∧
    cost S (f ∘ p) (fun i => i ∈ (∅ : Set S) → D) (Scalar.fullDiagonal ∅ D) = 0 := by
  have hi : ¬ (∅ : Set S).Nonempty := Set.not_nonempty_iff_eq_empty.mpr rfl
  have hd : Scalar.fullDiagonal (𝕜 := 𝕜) (∅ : Set S) D = fun _ => 1 := by
    funext x
    exact if_pos ⟨Classical.choice (inferInstance : Nonempty D),
      fun i h => (hi ⟨i,h⟩).elim⟩
  refine ⟨hd,?_⟩
  rw [hd]
  have hn : (fun _ : ∀ i, i ∈ (∅ : Set S) → D => (1 : 𝕜)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h (fun i h => (hi ⟨i,h⟩).elim))
  rcases subsingleton_or_nontrivial S with hs | hs
  · letI := hs
    exact collapse S (f ∘ p) _ _ hn
  · letI := hs
    have hf := planeInjection1444 dist dist_self f iso
    have hinj := hf.comp hp
    obtain ⟨a,b,hab⟩ := exists_pair_ne S
    obtain ⟨_,_,Q,_,hQ⟩ := systems S (f ∘ p) hinj ⟨a,b,dist_pos.mpr (hinj.ne hab)⟩
    have hv : Q.value (fun i => i ∈ (∅ : Set S) → D) (fun _ => 1) = 1 := by
      rw [← Q.unit (1 : 𝕜) one_ne_zero]
      apply le_antisymm
      · exact Q.pullback_le (D := fun i => i ∈ (∅ : Set S) → D) (E := fun _ => Unit)
          (fun _ _ => ()) (fun _ => 1)
      · exact Q.pullback_le (D := fun _ => Unit) (E := fun i => i ∈ (∅ : Set S) → D)
          (fun i _ h => (hi ⟨i,h⟩).elim) (fun _ => 1)
    rw [hQ _ _ hn, hv, Real.log_one, zero_div, mul_zero]

#print axioms u30_empty
end
end Q484.Perimeter
