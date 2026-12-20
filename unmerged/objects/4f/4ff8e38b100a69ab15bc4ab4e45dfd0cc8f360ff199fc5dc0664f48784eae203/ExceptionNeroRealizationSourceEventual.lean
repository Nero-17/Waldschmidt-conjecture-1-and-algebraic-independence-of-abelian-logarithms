import Q484.Crystal.ExceptionNeroRealizationSourceFamily
import Q484.MixedSlots.ThreeShiftLattice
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

theorem sourceEventualFamily (hB : ∀ a, (B a).det ≠ 0) (den : ℕ) (hden : 0 < den)
    (D : Matrix (Fin d) (Fin d) (MvPolynomial (I × Fin 5) ℤ))
    (h : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (D i j) = den • sourceT w first e B i j)
    {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ] [Normal K L]
    {W : Option I → WeierstrassCurve.Affine K} (b : ∀ i, CurveBetti (W i) L)
    {E : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (E a) L)
    (q : ∀ a : I × Fin 4, Point ((W (some a.1)).baseChange L) →+ Point ((E a).baseChange L))
    (hq : ∀ a (γ : L ≃ₐ[K] L) x, q a (γ • x) = γ • q a x)
    (m : I × Fin 4 → ℕ) (hm : ∀ a, 0 < m a) (A : I × Fin 4 → Mat2 ℤ)
    (scale : ∀ a, (A a).map (Int.castRingHom ℚ) = (m a : ℚ) • B a)
    (α : I × Fin 4 → ℂ)
    (hexp : ∀ (a : I × Fin 4) x z, complexPointEmbedding (W (some a.1)) L x = (b (some a.1)).exp z →
      complexPointEmbedding (E a) L (q a x) = (c a).exp (α a*z))
    (hΛ : ∀ a : I × Fin 4, ∀ x y : ℤ, α a * (b (some a.1)).Λ (x,y) =
      (c a).Λ (A a 0 0*x + A a 0 1*y, A a 1 0*x + A a 1 1*y))
    (N : ℕ → ℕ) (M : ℕ → Type) [∀ r, Field (M r)]
    [∀ r, Algebra K (M r)] [∀ r, Algebra (M r) L]
    [∀ r, IsScalarTower K (M r) L] [∀ r, Normal K (M r)]
    (fixed : ∀ᶠ r in atTop, ∀ γ : L ≃ₐ[K] L, γ.restrictNormal (M r) = 1 →
      ∀ a, ∀ x : killedBy (N r) (Point ((E a).baseChange L)), γ • x.val = x.val)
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
  obtain ⟨bound,H⟩ := sourceActual w first e B hB den hden D h b c q hq m hm
  obtain ⟨n,hn⟩ := eventually_atTop.1 (eventually_all.mpr
    fun a => threeShiftIntegralOne (A a) (m a) (B a) (scale a))
  obtain ⟨r₀,hr⟩ := eventually_atTop.1
    (nz.and (hd.and ((large bound).and ((large n).and (good.and fixed)))))
  have single (r : ℕ) : ∃ U : (M r ≃ₐ[K] M r) →* (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
      r₀ ≤ r →
      (∀ [NeZero (N r)] (γ : L ≃ₐ[K] L), (U (γ.restrictNormal (M r))).val =
        physical w first (fun a => (c a).finiteMatrix (N r) (NeZero.ne (N r)) γ) e) ∧
      ∀ (u : I × Fin 5 → ℤ) (p : ↥(pool r)),
        ∃ (γ : M r ≃ₐ[K] M r) (V : Matrix (Fin d) (Fin d) (ZMod p.val)) (t : ZMod p.val),
          (D.map (eval u)).map (Int.castRingHom (ZMod p.val)) = t • V ∧
          ∀ v, (if h : p.val ∣ N r then threeShiftRho U h k else 1) γ v =
            (Q484.General.tensorMatrix k V).mulVec v := by
    by_cases o : r₀ ≤ r
    · obtain ⟨ne,dv,hb,hl,hg,hf⟩ := hr r o
      letI : NeZero (N r) := ⟨ne⟩
      obtain ⟨U,hU,hγ⟩ := H (N r) (M r) hf
      refine ⟨U,fun _ => ⟨fun γ => hU γ,?_⟩⟩
      intro u p
      let l : Nat.Primes := ⟨p.val,Fact.out⟩
      obtain ⟨γ,hγ'⟩ := hγ l (dv p) (hb p) (hg p) (fun a =>
        (three_betti_lattice (b (some a.1)) (c a) (q a) (α a) (A a) (hexp a) (hΛ a)
          p.val l.property.ne_zero).trans (hn p.val (hl p) a)) u
      refine ⟨γ,(threeShiftMatrix U (dv p) γ).val,den,hγ',?_⟩
      rw [dif_pos (dv p)]
      exact fun _ => rfl
    · exact ⟨1,fun h => (o h).elim⟩
  choose U hU using single
  refine ⟨U,?_,?_⟩
  · filter_upwards [eventually_ge_atTop r₀] with r h₀
    exact (hU r h₀).1
  · intro u
    filter_upwards [eventually_ge_atTop r₀] with r h₀
    exact fun p _ => (hU r h₀).2 u p

end Q484.Crystal.NeroFirstCopy
