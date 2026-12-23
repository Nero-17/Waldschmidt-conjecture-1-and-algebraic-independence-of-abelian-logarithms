import N51_plane
import N51_boundary
namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical
noncomputable section

theorem n51 {𝕜 X : Type} [Field 𝕜] [CharZero 𝕜] [MetricSpace X]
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
    ∀ V : Set (ℝ × ℝ), V.Finite → V.Nonempty →
      (f '' V).Finite ∧ (f '' V).Nonempty ∧
      price (f '' V) = (∫ θ in (0 : ℝ)..Real.pi, width (convexHull ℝ V) θ) / 2 ∧
      (∃ (p : ℕ → ℝ × ℝ) (n : ℕ), boundaryOrder51 p n ∧
        boundarySites51 p n ⊆ V ∧ convexHull ℝ (boundarySites51 p n) = convexHull ℝ V ∧
        price (f '' V) = closedSum51 cartesianLength p n / 2) ∧
      (∀ (r : ℕ → ℝ × ℝ) (m : ℕ), boundaryOrder51 r m →
        convexHull ℝ (boundarySites51 r m) = convexHull ℝ V →
        price (f '' V) = closedSum51 cartesianLength r m / 2) ∧
      (∀ a b : ℝ × ℝ, convexHull ℝ V = convexHull ℝ ({a,b} : Set (ℝ × ℝ)) →
        price (f '' V) = dist (f a) (f b)) ∧
      (∀ a : ℝ × ℝ, V = {a} → price (f '' V) = 0) := by
  intro V hv hn
  obtain ⟨hf,hnf,hprice⟩ :=
    (n51_plane f iso price cost full insertTrivial wire collapse systems).2.1 V hv hn
  have boundary := n51_boundary f iso price cost full insertTrivial wire collapse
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
      exact ⟨ht,Q,hc⟩) V hv hn
  obtain ⟨p,n,hp,hs,he,hper,hi,hu⟩ := boundary
  have segmentPrice (a b : ℝ × ℝ)
      (hab : convexHull ℝ V = convexHull ℝ ({a,b} : Set (ℝ × ℝ))) :
      price (f '' V) = dist (f a) (f b) := by
    rw [hprice, δ_hull V {a,b} hv hn (by simp) (by simp) hab, δ_pair,
      ← iso a b, ← iso b a, dist_comm (f b) (f a)]
    ring
  refine ⟨hf,hnf,?_,⟨p,n,hp,hs,he,hper⟩,?_,segmentPrice,?_⟩
  · rw [← hi]
    exact hper
  · intro r m hr hm
    rw [hu r m hr hm]
    exact hper
  · intro a ha
    exact (segmentPrice a a (by simp [ha])).trans (dist_self _)

end
end Q484.Perimeter
