import Q484.Katz.Entry77Legendre
namespace Q484.Katz
open Q484.CrystalFull
variable {σ K L : Type} [Fintype σ] [NormedField K] [CharZero K]
  [Field L] [CharZero L] [Algebra L K]

theorem flexLine_eval (a v : σ → K) (i : σ) (ha : a i = 0) (hv : v i = 1)
    (p : Polynomial K) :
    MvPolynomial.aeval (jetShiftLine a v)
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K) p) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) p := by
  have h : (MvPolynomial.aeval (jetShiftLine a v)).comp
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K)) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) := by
    ext
    simp [jetShiftLine,ha,hv]
  exact DFunLike.congr_fun h p

theorem flexLine_invariants (t₀ : L) (a v : σ → K) (i : σ)
    (ha : a i = 0) (hv : v i = 1) :
    let U := Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K)
      ((entry77LegA t₀).map (algebraMap L K))
    let V := Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ K)
      ((entry77LegB t₀).map (algebraMap L K))
    MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegA t₀).map (algebraMap L K)) ∧
    MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) ((entry77LegB t₀).map (algebraMap L K)) :=
  ⟨flexLine_eval a v i ha hv _,flexLine_eval a v i ha hv _⟩

end Q484.Katz
