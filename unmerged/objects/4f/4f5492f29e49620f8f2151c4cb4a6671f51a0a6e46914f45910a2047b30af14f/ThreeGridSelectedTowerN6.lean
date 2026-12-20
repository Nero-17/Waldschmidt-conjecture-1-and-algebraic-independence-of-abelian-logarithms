import Q484.MixedSlots.ThreeGridTowerN6
import Q484.MixedSlots.ThreeGridPrimeWindowN6
import Q484.MixedSlots.ThreeGridSelectedDivisorsN6
import Q484.Crystal.ExceptionNeroRealizationSourceNormalizedTower
import Q484.Crystal.ExceptionNeroRealizationSourceEventual
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open CategoryTheory.Limits
open Q484.Curve WeierstrassCurve.Projective
attribute [local instance] chartElliptic
open Q484.MixedSlots Q484.CrystalFull MvPolynomial
open scoped Classical
attribute [local instance] primeFact
open Q484.Main Q484.General
theorem sourceSelectedTowerN6 {K L I X : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    [IsAlgClosed L] [CharZero L] [DecidableEq L] [IsGalois K L]
    [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ] [Fintype X]
    {A : AbelianVariety K} (E : VectorExtension A)
    {W : I × Fin 4 → WeierstrassCurve.Affine K}
    (Y : I × Fin 4 → AbelianVariety K)
    (pr : ∀ a, A.variety ⟶ (Y a).variety) [∀ a, IsMonHom (pr a)]
    (lim : IsLimit (Fan.mk A.variety pr))
    [∀ a, (W a).IsElliptic]
    (rep : ∀ a, fieldRows (Y a).variety L → ellipticTriple ((W a).baseChange L).toProjective)
    (repC : ∀ a, fieldRows (Y a).variety ℂ → ellipticTriple ((W a).baseChange ℂ).toProjective)
    (separate : ∀ a x y, (rep a x).val ≈ (rep a y).val → x = y)
    (exhaust : ∀ a (P : ellipticTriple ((W a).baseChange L).toProjective),
      ∃ x, (rep a x).val ≈ P.val)
    (plus : ∀ a x y, (rep a (x+y)).val ≈
      ((W a).baseChange L).toProjective.add (rep a x).val (rep a y).val)
    (base : ∀ a (φ : L →ₐ[K] ℂ) x,
      (repC a (restrictPoints (Y a).variety (receivingArrow φ) x)).val ≈ φ ∘ (rep a x).val)
    (R : E.points) (milne : A.MilneFiniteFlat)
    (hg : milneGoodModel A) (het : milneNormalization L A)
    (hFW : ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] (T : Finset ℕ),
      fwDifferentBound K M T)
    (expE : (X → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    (imag : K) (himag : imag^2 = -1)

    {J : Type} [DecidableEq I] [Fintype I] [Fintype J] {d₀ : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d₀)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

(hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (poly : Matrix (Fin d₀) (Fin d₀) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (poly i j) = den • sourceT w first e B i j)
    {src : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (src i) L)
    (c : ∀ a, CurveBetti (W a) L)
    (q : ∀ a : I × Fin 4, WeierstrassCurve.Affine.Point ((src (some a.1)).baseChange L) →+ WeierstrassCurve.Affine.Point ((W a).baseChange L))
    (hq : ∀ a (aut₀ : L ≃ₐ[K] L) x, q a (aut₀ • x) = aut₀ • q a x)
    (mult : I × Fin 4 → ℕ) (hm : ∀ a, 0 < mult a) (mat : I × Fin 4 → Mat2 ℤ)
    (hscale : ∀ a, (mat a).map (Int.castRingHom ℚ) = (mult a : ℚ) • B a)
    (α : I × Fin 4 → ℂ)
    (hexp : ∀ (a : I × Fin 4) x z, complexPointEmbedding (src (some a.1)) L x = (b (some a.1)).exp z →
      complexPointEmbedding (W a) L (q a x) = (c a).exp (α a*z))
    (hΛ : ∀ a : I × Fin 4, ∀ x y : ℤ, α a * (b (some a.1)).Λ (x,y) =
      (c a).Λ (mat a 0 0*x + mat a 0 1*y, mat a 1 0*x + mat a 1 1*y))
    {κ : Type} [Fintype κ] [DecidableEq κ] (mark : κ) (dir : κ → ℂ)
    (initial : Set (κ → ℤ)) (bn dn : ℕ) (hb : 0 < bn) (j aux : ℕ → ℕ)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt mark dir initial k 3 bn dn r (j r) (aux r)
      (primeWindowSet (window bn r (j r))))
    (eq : ∀ r, m r = sampledIndex (Q484.General.stageSystem dir initial dn (level bn dn) (cutoff bn)
      r (j r)) (primeWindowSet (window bn r (j r))) (aux r))
    (good : ∀ᶠ p : Nat.Primes in cofinite, GoodPlace b p) :
    let pool := fun r => primeWindowSet (window bn r (j r))
    let d := Fintype.card X ^ 2 + Fintype.card X + 1
    ∃ F : ℕ → IntermediateField K L, ∃ _nf : ∀ r, NumberField (F r),
      ∃ _fin : ∀ r, FiniteDimensional K (F r), ∃ _norm : ∀ r, Normal K (F r),
      ∃ i : K, i ^ 2 = -1 ∧ (∀ᶠ r in atTop,        m r ^ k ≠ 0 ∧
        (∀ gal : L ≃ₐ[K] L, gal.restrictNormal (F r) = 1 →
          ∀ a, ∀ x : killedBy (m r ^ k) (WeierstrassCurve.Affine.Point ((W a).baseChange L)), gal • x.val = x.val) ∧
        (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤ (m r : ℝ)^(k*(d+1)+1) ∧
        ∃ emb : F r →ₐ[K] ℂ, (∀ x : F r, emb x = algebraMap L ℂ (x : L)) ∧
          emb (algebraMap K (F r) i) = Complex.I ∧
          ∀ [NeZero (m r ^ k)], ∃ ζ : F r, emb ζ = ZMod.stdAddChar (1 : ZMod (m r ^ k)) ∧
            ζ ^ (m r ^ k) = 1) ∧
    ∃ U : ∀ r, (F r ≃ₐ[K] F r) →* (Matrix (Fin d₀) (Fin d₀) (ZMod (m r ^ k)))ˣ,
      (∀ᶠ r in atTop, ∀ [NeZero (m r ^ k)] (aut₀ : L ≃ₐ[K] L), (U r (aut₀.restrictNormal (F r))).val =
        physical w first (fun a => (c a).finiteMatrix (m r ^ k) (NeZero.ne (m r ^ k)) aut₀) e) ∧
      ∀ u : I × Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(pool r),
        ((poly.map (MvPolynomial.eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (aut₀ : F r ≃ₐ[K] F r) (V : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (t : ZMod p.val),
          (poly.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val)) = t • V ∧
          ∀ v, (if h : p.val ∣ m r ^ k then threeShiftRho (U r) h k else 1) aut₀ v = (Q484.General.tensorMatrix k V).mulVec v := by
  intro pool
  have hd : ∀ᶠ r in atTop, ∀ p : ↥(pool r), p.val ∣ m r ^ k := by
    filter_upwards [firstSelectedDivisorsN6 sel] with r hr
    rw [eq r]
    exact hr.2.2
  have large (n : ℕ) : ∀ᶠ r in atTop, ∀ p : ↥(pool r), n ≤ p.val := by
    filter_upwards [threeGridPrimeWindowN6 b good hb (eventually_ge_atTop n)] with r hr
    exact fun p => (hr (j r) p).2
  refine sourceWindowTowerN6 (W := W) E Y pr lim rep repC separate exhaust plus base R milne hg het
    hFW expE onto ker scale k imag himag w first e B hB den hden poly h b c q hq mult hm mat hscale
    α hexp hΛ pool hd large ?_
  filter_upwards [threeGridPrimeWindowN6 b good hb (eventually_ge_atTop 0)] with r hr
  exact fun p => (hr (j r) p).1

#print axioms sourceSelectedTowerN6
end Q484.Crystal.NeroFirstCopy
