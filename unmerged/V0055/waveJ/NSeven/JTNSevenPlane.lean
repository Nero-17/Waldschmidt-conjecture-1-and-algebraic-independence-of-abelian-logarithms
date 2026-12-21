import JSNSevenPlane
import JQNSevenPlane
import JQNSevenFraction

namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L]

-- Q484, lines 4648–4649, applied to each stacked block.
theorem n7_hit_rank_fraction (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ S) :
    (M.map x).rank = (M.map (algebraMap S (FractionRing S))).rank := by
  classical
  let f := n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction hk)
  have e : M.map x = (M.map (algebraMap S (FractionRing S))).map f := by
    ext i j
    exact (n7_hit_fraction_apply x t ht (n7_chart_trdeg_of_fraction hk) (M i j)).symm
  rw [e]
  first
  | exact Matrix.rank_map_eq _ f
  | exact Matrix.rank_map_eq f _
  | exact Matrix.rank_map_eq _ f f.injective
  | exact Matrix.rank_map_eq f f.injective _
  | exact f.map_rank _
  | exact Matrix.rank_map _ f

theorem n7_hit_rank_and_minors (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ S) :
    (M.map x).rank = (M.map (algebraMap S (FractionRing S))).rank ∧
    ∀ n : ℕ, (∃ (r : Fin n ↪ ι) (c : Fin n ↪ κ), ((M.map x).submatrix r c).det ≠ 0) ↔
      (∃ (r : Fin n ↪ ι) (c : Fin n ↪ κ), (M.submatrix r c).det ≠ 0) :=
  ⟨n7_hit_rank_fraction x t ht hk M, n7_hit_minor_orders x t ht hk M⟩
end Q484.Curve
