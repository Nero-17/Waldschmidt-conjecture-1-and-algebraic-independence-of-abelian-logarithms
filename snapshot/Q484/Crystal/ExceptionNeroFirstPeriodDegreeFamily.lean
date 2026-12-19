import Q484.Crystal.ExceptionNeroFirstPeriodDegree
import Q484.MixedSlots.ThreeShiftUniformManyN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.Height WeierstrassCurve.Affine
open scoped ComplexConjugate
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem firstPeriodNegative (a b : ℂ) (h : 0 < (a / b).im) :
    0 < (conj a).re * (conj b).im - (conj a).im * (conj b).re := by
  rw [Complex.div_im] at h
  simp only [Complex.conj_re, Complex.conj_im]
  have hb : 0 < Complex.normSq b := by
    apply Complex.normSq_pos.mpr
    intro e
    simp [e] at h
  field_simp at h
  linarith

theorem firstPeriodDegreeFamily {K L I : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ]
    {E : I → WeierstrassCurve.Affine K} {F : I × Fin 4 → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (t : ∀ l, CurveBetti (F l) L)
    (q : ∀ l : I × Fin 4, Point ((E l.1).baseChange L) →+ Point ((F l).baseChange L))
    (Q : ∀ l : I × Fin 4, Point (((E l.1).baseChange L).baseChange ℂ) →+
      Point (((F l).baseChange L).baseChange ℂ))
    (α : I × Fin 4 → ℂ) (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (compat : ∀ l x, complexPointEmbedding (F l) L (q l x) =
      Q l (complexPointEmbedding (E l.1) L x))
    (natural : ∀ l z, Q l ((d l.1).exp z) = (t l).exp (α l * z))
    (period : ∀ l x y, α l * (d l.1).Λ (x,y) =
      (t l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (kill : ∀ l y, Q l y = 0 → firstDenominator l.2 ^ 2 • y = 0)
    (degree : ∀ l, Nat.card (q l).ker = firstDenominator l.2 ^ 2)
    (source : ∀ i, 0 < ((d i).Λ (1,0) / (d i).Λ (0,1)).im)
    (target : ∀ l, 0 < ((t l).Λ (1,0) / (t l).Λ (0,1)).im) :
    ∀ l, (R l).det = (firstDenominator l.2 : ℤ)^2 := by
  intro l
  let a := d l.1
  let b := t l
  have hc : α l ≠ 0 := by
    intro h
    let n := firstDenominator l.2 ^ 2
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (firstDenominator_ne l.2)
    have hz (z : ℂ) : a.exp z = 0 := by
      have e := kill l (a.exp (z / n)) (by rw [natural,h,zero_mul,map_zero])
      change n • a.exp (z / n) = 0 at e
      rw [← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hn] at e
      exact e
    obtain ⟨⟨x,y⟩,he⟩ := (a.exactness _).mp (hz (a.Λ (1,0) / 2))
    have eq : (x,y) + (x,y) = ((1,0) : ℤ × ℤ) := by
      apply a.hinj
      rw [map_add,he]
      ring
    have hx : x + x = 1 := congrArg Prod.fst eq
    omega
  have ori : 0 ≤ (R l).det := by
    let u := (starRingEnd ℂ).toAddMonoidHom.comp a.Λ
    let v := (starRingEnd ℂ).toAddMonoidHom.comp b.Λ
    refine firstPeriodOrientation u v (conj (α l)) (R l) ?_
      (firstPeriodNegative _ _ (source l.1)) (firstPeriodNegative _ _ (target l))
    intro x y
    exact (map_mul (starRingEnd ℂ) _ _).symm.trans (congrArg (starRingEnd ℂ) (period l x y))
  refine firstPeriodIndex a.exp b.exp (Q l) a.Λ b.Λ (α l) hc (R l) (firstDenominator l.2)
    a.exactness b.exactness a.hexp a.hinj b.hinj (natural l) (period l) ori ?_
  rw [← firstPeriodQuotientKernel a (q l) (Q l) (compat l) l.2 (kill l),← degree l]
  let e : (q l).ker → (q l).ker.map (complexPointEmbedding (E l.1) L) :=
    fun x => ⟨complexPointEmbedding (E l.1) L x.val, x.val, x.property, rfl⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y h
      exact Subtype.ext (complexPointEmbedding_injective (E l.1) L (congrArg Subtype.val h))
    · rintro ⟨y,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective e he).symm

#print axioms firstPeriodDegreeFamily
end Q484.Crystal.NeroFirstCopy
