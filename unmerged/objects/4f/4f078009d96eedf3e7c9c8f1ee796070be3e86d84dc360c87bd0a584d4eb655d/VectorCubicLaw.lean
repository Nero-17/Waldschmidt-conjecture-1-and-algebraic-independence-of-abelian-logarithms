import Q484.HeightFull.VectorPlaneTriple

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Curve
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

def vectorCubicOutput (R : Fin 3 → ℂ) (x y u m : ℂ) : Prop :=
  R 2 ≠ 0 ∧ R 0 / R 2 = m^2-x-u ∧ R 1 / R 2 = m*(x-R 0/R 2)-y

def vectorCubicCases (a : ℂ) (P Q R : Fin 3 → ℂ) : Prop :=
  let x := P 0 / P 2
  let y := P 1 / P 2
  let u := Q 0 / Q 2
  let v := Q 1 / Q 2
  (P 2 = 0 → ∃ c : ℂˣ, c • Q = R) ∧
  (Q 2 = 0 → ∃ c : ℂˣ, c • P = R) ∧
  (P 2 ≠ 0 → Q 2 ≠ 0 →
    (x = u → y = -v → R 2 = 0) ∧
    (x ≠ u → vectorCubicOutput R x y u ((y-v)/(x-u))) ∧
    (x = u → y = v → y ≠ 0 → vectorCubicOutput R x y u ((3*x^2+a)/(2*y))))

theorem vectorCubicLawPoint [DecidableEq ℂ] (W : WeierstrassCurve.Projective ℂ)
    [W.IsElliptic] (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (P Q R : ellipticTriple W)
    (cases : vectorCubicCases W.a₄ P.val Q.val R.val) :
    tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q := by
  obtain ⟨left,right,aff⟩ := cases
  by_cases p : P.val 2 = 0
  · rw [show tripleToAffine W P = 0 from WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero p,
      zero_add]
    exact (tripleToAffine_eq_iff W R Q).mpr (left p)
  by_cases q : Q.val 2 = 0
  · rw [show tripleToAffine W Q = 0 from WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero q,
      add_zero]
    exact (tripleToAffine_eq_iff W R P).mpr (right q)
  obtain ⟨opp,sec,tan⟩ := aff p q
  let x := P.val 0/P.val 2
  let y := P.val 1/P.val 2
  let u := Q.val 0/Q.val 2
  let v := Q.val 1/Q.val 2
  let E := W.toAffine
  have hn : E.a₁ = 0 := h₁
  have hm : E.a₂ = 0 := h₂
  have hk : E.a₃ = 0 := h₃
  change WeierstrassCurve.Projective.Point.toAffine W R.val =
    WeierstrassCurve.Projective.Point.toAffine W P.val +
    WeierstrassCurve.Projective.Point.toAffine W Q.val
  rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) p,
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr Q.property) q]
  by_cases neg : x = u ∧ y = E.negY u v
  · have h : y = -v := by simpa [negY,hn,hk] using neg.2
    rw [Point.add_of_Y_eq neg.1 neg.2,
      WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero (opp neg.1 h)]
  have out : vectorCubicOutput R.val x y u (E.slope x u y v) := by
    by_cases eq : x = u
    · have ne : y ≠ E.negY u v := fun h => neg ⟨eq,h⟩
      have same : y = v := by
        have hP := (ellipticTriple_iff W _).mpr P.property
        have hQ := (ellipticTriple_iff W _).mpr Q.property
        have hp : ∃ h : E.Nonsingular x y, True := by
          exact ⟨(WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero p).mp hP,trivial⟩
        have hq : ∃ h : E.Nonsingular u v, True := by
          exact ⟨(WeierstrassCurve.Projective.nonsingular_of_Z_ne_zero q).mp hQ,trivial⟩
        rcases (Point.X_eq_iff (h₁ := hp.choose) (h₂ := hq.choose)).mp eq with e|e
        · exact (Point.some.inj e).2
        · rw [Point.neg_some] at e
          exact (ne (Point.some.inj e).2).elim
      have nz : y ≠ 0 := by
        intro h
        apply ne
        simp [negY,hn,hk,← same,h]
      have sl : E.slope x u y v = (3*x^2+W.a₄)/(2*y) := by
        rw [slope_of_Y_ne eq ne]
        simp only [negY,hn,hm,hk,← same]
        change _ / _ = (3*x^2+E.a₄)/(2*y)
        congr 1 <;> ring
      rw [sl]
      exact tan eq same nz
    rw [slope_of_X_ne eq]
    exact sec eq
  obtain ⟨nr,ex,ey⟩ := out
  rw [Point.add_some neg,
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr R.property) nr,
    Point.some.injEq]
  constructor
  · exact ex.trans (by simp [addX,hn,hm])
  · rw [addY,negAddY,negY]
    simp only [hn,hk,zero_mul,sub_zero]
    rw [show E.addX x u (E.slope x u y v) = R.val 0/R.val 2 by rw [ex]; simp [addX,hn,hm]]
    rw [ey]
    ring

theorem vectorCubicLaw [DecidableEq ℂ] {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K)
    (W : WeierstrassCurve.Projective ℂ) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (coord : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple W,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      vectorCubicCases W.a₄ P.val Q.val R.val) :
    ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple W,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine W R = tripleToAffine W P + tripleToAffine W Q :=
  fun x y P Q R hx hy hr => vectorCubicLawPoint W h₁ h₂ h₃ P Q R (coord x y P Q R hx hy hr)

#print axioms vectorCubicLaw
end
end Q484.HeightFull
