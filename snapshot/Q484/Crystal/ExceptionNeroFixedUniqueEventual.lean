import Q484.Crystal.ExceptionNeroRealizationSourceEventual
import Q484.Crystal.ExceptionNeroFirstQuotientAction
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.CrystalFull MvPolynomial Filter
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction primeFact
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem fixedUniqueEventual (hB : ∀ a, (B₀ a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B₀ i j)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Normal K L]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (q : ∀ a : I × Fin 4, Point ((W (some a.1)).baseChange L) →+ Point ((E a).baseChange L))
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (R₀ : I × Fin 4 → Mat2 ℤ)
    (scale : ∀ a, (R₀ a).map (Int.castRingHom ℚ) = (firstQuotientScale a.2 : ℚ) • B₀ a)
    (α : I × Fin 4 → ℂ)
    (hexp : ∀ (a : I × Fin 4) x z, complexPointEmbedding (W (some a.1)) L x = (b (some a.1)).exp z →
      complexPointEmbedding (E a) L (q a x) = (c a).exp (α a*z))
    (hΛ : ∀ a : I × Fin 4, ∀ x y : ℤ, α a * (b (some a.1)).Λ (x,y) =
      (c a).Λ (R₀ a 0 0*x + R₀ a 0 1*y, R₀ a 1 0*x + R₀ a 1 1*y))
    (N : ℕ → ℕ) (M : ℕ → Type) [∀ r, Field (M r)]
    [∀ r, Algebra K (M r)] [∀ r, Algebra (M r) L]
    [∀ r, IsScalarTower K (M r) L] [∀ r, Normal K (M r)]
    (onto : ∀ a, Function.Surjective (q a))
    (kill : ∀ a x, q a x = 0 → (4900 : ℕ) • x = 0)
    (fixed : ∀ᶠ r in atTop, ∀ γ : L ≃ₐ[K] L, γ.restrictNormal (M r) = 1 →
      ∀ a : I × Fin 4, ∀ x : killedBy (4900 * N r) (Point ((W (some a.1)).baseChange L)), γ • x.val = x.val)
    (pool : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(pool r), Fact p.val.Prime]
    (hd : ∀ᶠ r in atTop, ∀ p : ↥(pool r), p.val ∣ N r)
    (nz : ∀ᶠ r in atTop, N r ≠ 0)
    (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(pool r), n ≤ p.val)
    (good : ∀ᶠ r in atTop, ∀ p : ↥(pool r), GoodPlace b ⟨p.val,Fact.out⟩) :
    ∃ U : ∀ r, (M r ≃ₐ[K] M r) →* (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (γ : L ≃ₐ[K] L), (U r (γ.restrictNormal (M r))).val =
        physical w first (fun a => (c a).finiteMatrix (N r) (NeZero.ne (N r)) γ) e) ∧
      ∀ u : I × Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(pool r),
        ((D.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (γ : M r ≃ₐ[K] M r) (V : Matrix (Fin d) (Fin d) (ZMod p.val)) (t : ZMod p.val),
          (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) = t • V ∧
          ∀ v, (if h : p.val ∣ N r then threeShiftRho (U r) h k else 1) γ v = (Q484.General.tensorMatrix k V).mulVec v := by
  have hm (a : I × Fin 4) : 0 < firstQuotientScale a.2 := by
    obtain ⟨i,j⟩ := a
    change 0 < firstQuotientScale j
    fin_cases j <;> decide
  refine sourceEventualFamily w first e B₀ hB den hden D h b c q hq
    (fun a => firstQuotientScale a.2) hm R₀ scale α hexp hΛ N M ?_ pool hd nz large good
  filter_upwards [fixed] with r hr
  intro γ hγ a y
  obtain ⟨x,hx⟩ := onto a y.val
  have hy : (N r) • y.val = 0 := y.property
  have hkill : (4900 * N r) • x = 0 := by
    rw [mul_smul]
    apply kill a
    rw [map_nsmul,hx,hy]
  have hfix : γ • x = x := hr γ hγ a ⟨x,hkill⟩
  rw [← hx, ← hq a γ x, hfix]

#print axioms fixedUniqueEventual
end Q484.Crystal.NeroFirstCopy