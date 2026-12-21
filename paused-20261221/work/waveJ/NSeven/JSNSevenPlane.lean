import JUNSevenPlane
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L]
theorem n7_hit_submatrix_nonzero (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} (M : Matrix ι κ S) {n : ℕ} (r : Fin n ↪ ι) (c : Fin n ↪ κ) :
    ((M.map x).submatrix r c).det ≠ 0 ↔ (M.submatrix r c).det ≠ 0 := by
  exact n7_hit_minor_fraction_direct x t ht hk (M.submatrix r c)
theorem n7_hit_minor_orders (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} (M : Matrix ι κ S) (n : ℕ) :
    (∃ (r : Fin n ↪ ι) (c : Fin n ↪ κ), ((M.map x).submatrix r c).det ≠ 0) ↔
    (∃ (r : Fin n ↪ ι) (c : Fin n ↪ κ), (M.submatrix r c).det ≠ 0) := by
  exact exists_congr fun r => exists_congr fun c => n7_hit_submatrix_nonzero x t ht hk M r c
end Q484.Curve
