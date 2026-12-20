import Q484.HeightFull.RankStopSectionCenter
namespace Q484.Height
open ComplexFactor MarkedProjection
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem rankStopSectionCenterMultiple (mult : ℕ) {N : ℕ} [NeZero N]
    (D : I → PointBiextension A L) {ι : A →+ C} {u : I → ℂ →+ C}
    {Λ η : I → ℤ × ℤ →+ ℂ} (V : ∀ i, (D i).Coordinates ι (u i) (Λ i) (η i))
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    (lift : ∀ i j, U →+ (D i).H (φ (mark i j)))
    (proj : ∀ i j x, (D i).π (φ (mark i j)) (lift i j x) = φ (π i x))
    (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (basis : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x, (basis x).1 = 0 → ∀ i, π i x.val = 0)
    (col : ∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
      (D i).j (φ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val)
    (P Q : U) (hQ : N • Q = P) (z t : I → ℂ) (γ : PairIndex I → ℂ)
    (q : ∀ i, upperMarks i → ℂ)
    (hp : ∀ i j, ι (φ (mark i j)) = u i (q i j))
    (hq : ∀ i, ι (φ (π i Q)) = u i (z i / N))
    (base : ∀ i j, (V i).value (φ (mark i j)) (lift i j P) (z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j)) :
    ∃ b : PairIndex I → ZMod N, let Q' := mult • (Q + (basis.symm (0,b)).val)
    N • Q' = mult • P ∧ (∀ i, ι (φ (π i Q')) = u i ((mult • z i) / N)) ∧
    ∀ i j, (V i).value (φ (mark i j)) (lift i j Q') ((mult • z i) / N) (q i j) =
      Complex.exp (centerExtend (mult • γ) (.inl i) j / N - (mult • t i) / N * q i j) := by
  obtain ⟨b,h⟩ := rankStopSectionCenter D V φ π mark lift proj root hroot basis row col P Q hQ z t γ q hp hq base
  let y := Q + (basis.symm (0,b)).val
  have hy : N • y = P := h.1
  have hyq (i : I) : ι (φ (π i y)) = u i (z i / N) := by
    rw [show π i y = π i Q from h.2.1 i,hq]
  have muldiv (c : ℂ) : (mult • c) / N = mult • (c / N) := by
    rw [nsmul_eq_mul,nsmul_eq_mul,mul_div_assoc]
  refine ⟨b, ?_⟩
  intro Q'
  change N • (mult • y) = _ ∧ _ ∧ _
  refine ⟨by rw [smul_comm,hy], ?_, ?_⟩
  · intro i
    change ι (φ (π i (mult • y))) = _
    rw [map_nsmul,map_nsmul,map_nsmul,hyq,muldiv,map_nsmul]
  · intro i j
    change (V i).value _ (lift i j (mult • y)) _ _ = _
    have hc : (V i).value (φ (mark i j)) (lift i j y) (z i / N) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := h.2.2 i j
    rw [map_nsmul,muldiv,PointBiextension.first_power (V i) mult _ _ _ _ (hp i j)
      (by rw [proj,hyq]),hc,← Complex.exp_nat_mul]
    congr 1
    simp only [centerExtend,Pi.smul_apply,nsmul_eq_mul]
    ring
#print axioms rankStopSectionCenterMultiple
end Q484.Height
