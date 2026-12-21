import Q484.Crystal.ExceptionNeroRealizationSourceActual
import Q484.MixedSlots.ThreeShiftIntegral

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.CrystalFull MvPolynomial Filter
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction primeFact
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] {k d : ℕ}
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)

theorem sourceFamily (hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Normal K L]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (q : ∀ a : I × Fin 4, Point ((W (some a.1)).baseChange L) →+ Point ((E a).baseChange L))
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (m : I × Fin 4 → ℕ) (hm : ∀ a, 0 < m a) (A : I × Fin 4 → Mat2 ℤ)
    (scale : ∀ a, (A a).map (Int.castRingHom ℚ) = (m a : ℚ) • B a)
    (lattice : ∀ a (n : ℕ) (hn : n ≠ 0),
      threeBettiMatrix (b (some a.1)) (c a) n hn (q a) = (A a).map (Int.castRingHom (ZMod n)))
    (N : ℕ → ℕ) [∀ r, NeZero (N r)] (M : ℕ → Type) [∀ r, Field (M r)]
    [∀ r, Algebra K (M r)] [∀ r, Algebra (M r) L]
    [∀ r, IsScalarTower K (M r) L] [∀ r, Normal K (M r)]
    (fixed : ∀ r, ∀ γ : L ≃ₐ[K] L, γ.restrictNormal (M r) = 1 →
      ∀ a, ∀ x : killedBy (N r) (Point ((E a).baseChange L)), γ • x.val = x.val)
    (pool : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(pool r), Fact p.val.Prime]
    (hd : ∀ r, ∀ p : ↥(pool r), p.val ∣ N r)
    (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p : ↥(pool r), n ≤ p.val)
    (good : ∀ᶠ r in atTop, ∀ p : ↥(pool r), GoodPlace b ⟨p.val,Fact.out⟩) :
    ∃ U : ∀ r, (M r ≃ₐ[K] M r) →* (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
      (∀ r (γ : L ≃ₐ[K] L), (U r (γ.restrictNormal (M r))).val =
        physical w first (fun a => (c a).finiteMatrix (N r) (NeZero.ne (N r)) γ) e) ∧
      ∀ u : I × Fin 5 → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(pool r),
        ((D.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (γ : M r ≃ₐ[K] M r) (V : Matrix (Fin d) (Fin d) (ZMod p.val)) (t : ZMod p.val),
          (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) = t • V ∧
          ∀ v, threeShiftRho (U r) (hd r p) k γ v = (Q484.General.tensorMatrix k V).mulVec v := by
  obtain ⟨bound,H⟩ := sourceActual w first e B hB den hden D h b c q hq m hm
  choose U hU hγ using fun r => H (N r) (M r) (fixed r)
  refine ⟨U,hU,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_all.mpr
    fun a => threeShiftIntegralOne (A a) (m a) (B a) (scale a))
  intro u
  filter_upwards [large bound,large n,good] with r hb hl hg
  intro p _
  let l : Nat.Primes := ⟨p.val, Fact.out⟩
  obtain ⟨γ,hγ'⟩ := hγ r l (hd r p) (hb p) (hg p) (fun a =>
    (lattice a p.val l.property.ne_zero).trans (hn p.val (hl p) a)) u
  exact ⟨γ,(threeShiftMatrix (U r) (hd r p) γ).val,den,hγ',fun _ => rfl⟩

end Q484.Crystal.NeroFirstCopy
