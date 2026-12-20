import Q484.Crystal.ExceptionNeroFirstManyBettiEquality
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

open Q484.MixedSlots Q484.Height WeierstrassCurve.Affine
theorem cupFamily23 {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {m : ℕ}
    (δ : ℂ) (hd : δ ≠ 0)
    {L₀ : Type} [Field L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] 
    {Y : Fin m → WeierstrassCurve.Affine F}
    {Z : Fin m × Fin 4 → WeierstrassCurve.Affine F}
    (bet : ∀ i, CurveBetti (Y i) L₀) (out : ∀ l, CurveBetti (Z l) L₀)
    (q : Fin m → ℤ × ℤ →+ ℂ) (q' : Fin m × Fin 4 → ℤ × ℤ →+ ℂ)
    (u : ∀ l : Fin m × Fin 4, Point ((Y l.1).baseChange L₀) →+ Point ((Z l).baseChange L₀))
    (v : ∀ l : Fin m × Fin 4, Point (((Y l.1).baseChange L₀).baseChange ℂ) →+
      Point (((Z l).baseChange L₀).baseChange ℂ))
    (compat : ∀ l x, complexPointEmbedding (Z l) L₀ (u l x) =
      v l (complexPointEmbedding (Y l.1) L₀ x))
    (degree : ∀ l, Nat.card (u l).ker = firstQuotientScale l.2 ^ 2)
    (orient : ∀ i, 0 < ((bet i).Λ (1,0) / (bet i).Λ (0,1)).im)
    (orient' : ∀ l, 0 < ((out l).Λ (1,0) / (out l).Λ (0,1)).im)
    (hΩ : ∀ i, (!![(bet i).Λ (1,0),(bet i).Λ (0,1);q i (1,0),q i (0,1)] : M₂).det = δ)
    (hΩ' : ∀ l, (!![(out l).Λ (1,0),(out l).Λ (0,1);q' l (1,0),q' l (0,1)] : M₂).det = δ)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l)
    (uniform : ∀ l z, v l ((bet l.1).exp z) =
      (out l).exp (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z))
    (lift : ∀ (l : Fin m × Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) * (bet l.1).Λ (x,y) =
      (out l).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Fin m → Type) (H : Fin m × Fin 4 → Type)
    [∀ i, AddCommGroup (G i)] [∀ l, AddCommGroup (H l)]
    (ex : ∀ i, ℂ × ℂ →+ G i) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin m × Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin m × Fin 4) z, ex l.1 z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 1 1)))
    (source : ∀ i v, ex i ((bet i).Λ v,q i v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, (out l).Λ v = z ∧ q' l v = r)
    : ∀ l, (A l).det = 1 := by
  have kill : ∀ l y, v l y = 0 → firstQuotientScale l.2 ^ 2 • y = 0 := by
    intro l y hy
    have pos : 0 < Nat.card (u l).ker := by
      rw [degree l]
      exact pow_pos (show 0 < firstQuotientScale l.2 from
        (show ∀ i, 0 < firstQuotientScale i by decide) l.2) 2
    rw [← degree l]
    exact firstPeriodKill (bet l.1) (out l) (u l) (v l) (compat l) _
      (uniform l) (R l) (lift l) pos y hy
  have idx := firstPeriodDegreeFamily bet out u v
    (fun l => algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0))
    R compat uniform lift kill degree orient orient'
  let Λ := fun i => (bet i).Λ
  let Λ' := fun l => (out l).Λ
  have inj := fun l => (out l).hinj
  have hdp (l : Fin m × Fin 4) : 0 < firstQuotientScale l.2 := by
    have h (j : Fin 4) : 0 < firstQuotientScale j := by fin_cases j <;> decide
    exact h _
  let Ω := fun i => (!![Λ i (1,0),Λ i (0,1);q i (1,0),q i (0,1)] : M₂)
  let Ω' := fun l => (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂)
  have period (l : Fin m × Fin 4) :
      (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ) :=
    firstBostLie (algebraMap F ℂ) (ex l.1) (ey l) (df l)
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (per l) (A l) (B l) (R l)
      (firstQuotientScale l.2) (hdp l) (scale l) (col₀ l) (col₁ l) (b l) (Λ l.1) (q l.1) (Λ' l) (q' l)
      (inj l) (lift l) (source l.1) (target l)
  have hB := fun l => firstIndex (R l) (B l) (firstQuotientScale l.2) (hdp l) (scale l) (idx l)
  have ha := fun l => firstIntegral (algebraMap F ℂ) (A l) (B l) (Ω l.1) (Ω' l) δ hd
    (hΩ l.1) (hΩ' l) (hB l) (period l)
  exact ha
#print axioms cupFamily23
end Q484.Crystal.NeroFirstCopy
