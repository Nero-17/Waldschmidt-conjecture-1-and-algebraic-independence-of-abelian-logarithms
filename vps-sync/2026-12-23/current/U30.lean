import U30_rhombus
import U30_alphabet
import Q484.Perimeter.FlatLaw

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem u30_flat_law {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : Scalar.WholePlane 𝕜 Δ) (diag : G.diagonals)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b) :
    ProbeFlatLaw ∧ ExternalFlatPrice Δ := by
  refine ⟨ordinary_flat_law, fun V hv nv => ?_⟩
  exact (sub_eq_zero.mp (Scalar.u30_rhombus G diag pos pair hv nv)).symm

theorem u30_all_supports {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
      ∃ t : ℝ, 0 < t ∧ ∃ Q : Scalar.OrdinarySystem 𝕜 S,
        Q.value (fun i => i ∈ (Set.univ : Set S) → Fin 2) (Scalar.fullDiagonal Set.univ (Fin 2)) = 2 ∧
        ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 →
          cost S p D V = t * (Real.log (Q.value D V) / Real.log 2)) :
    (∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty → price (f '' V) = δ V) ∧
    ∀ (S : Type) [Fintype S] [DecidableEq S] [Nonempty S]
      (p : S → ℝ × ℝ), Function.Injective p →
      ∀ (I : Set S) (D : Type) [Fintype D] [Nonempty D],
        let v := cost S (f ∘ p) (fun i => i ∈ I → D) (Scalar.fullDiagonal I D)
        v = δ (p '' I) * (Real.log (Fintype.card D) / Real.log 2) ∧
        (Fintype.card D = 1 → v = 0) ∧ (Subsingleton S → v = 0) ∧
        (I = ∅ → v = 0) := by
  have small : ∀ (S : Type) [Fintype S] [Subsingleton S] [Nonempty S] (p : S → X)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → 𝕜), V ≠ 0 → cost S p D V = 0 := by
    intro S _ _ _ p D _ V hn
    exact collapse S p D V hn
  refine ⟨(u30_atg_normalized f iso price cost full insertTrivial wire collapse systems).1, ?_⟩
  intro S _ _ _ p hp I D _ _ v
  have law := u30_alphabet f iso price cost full insertTrivial wire small
    (by
      intro T _ q hq hd
      obtain ⟨t, ht, Q, hQ, hc⟩ := systems T q hq hd
      obtain ⟨i, _, _⟩ := hd
      letI : Nonempty T := ⟨i⟩
      have nz : Scalar.fullDiagonal (𝕜 := 𝕜) (Set.univ : Set T) (Fin 2) ≠ 0 := by
        intro hz
        have one : Scalar.fullDiagonal (𝕜 := 𝕜) (Set.univ : Set T) (Fin 2)
            (fun _ _ => 0) = 1 := if_pos ⟨0, fun _ _ => rfl⟩
        exact one_ne_zero (one.symm.trans (congrFun hz (fun _ _ => 0)))
      have eq := (full T q hq).symm.trans (hc _ _ nz)
      rw [hQ, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one] at eq
      rw [eq]
      exact ⟨ht,Q,hc⟩) S p hp I D
  refine ⟨law.1, law.2.1, law.2.2, ?_⟩
  intro h
  dsimp only [v]
  subst I
  -- Substitution retains the classical membership decision for I, whereas
  -- u30_empty uses the canonical decision for the empty set.
  have transport (A : S → Type) (V : (∀ i, A i) → 𝕜)
      (a b : ∀ i, Fintype (A i)) :
      @cost S _ (f ∘ p) A a V = 0 → @cost S _ (f ∘ p) A b V = 0 := by
    have eq : a = b := funext fun i => Subsingleton.elim (a i) (b i)
    subst b
    exact id
  exact transport (fun i => i ∈ (∅ : Set S) → D) (Scalar.fullDiagonal ∅ D) _ _
    (u30_empty f iso cost small systems S p hp D).2

end
end Q484.Perimeter
