import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceSlopeBallSum

namespace Q484.JointCrystal
open Q484.Crystal Filter WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k]
    {W : WeierstrassCurve.Affine k} [W.IsElliptic] [DecidableEq W.FunctionField]
set_option maxHeartbeats 1800000

private def Ev (A : TraceAtlas W) (x : W.FunctionField) (f : W.Point → k) : Prop :=
  ∀ᶠ p in cofinite, (A.F p x).coeff 0 = f p

variable {A : TraceAtlas W} {x y : W.FunctionField} {f g : W.Point → k}

private theorem Ev.mul (h : Ev A x f) (l : Ev A y g) :
    Ev A (x*y) (fun p => f p * g p) := by
  filter_upwards [h,l,A.regular x,A.regular y] with p a b c d
  rw [map_mul, trace_coeff_zero_mul _ _ c d,a,b]

private theorem Ev.add (h : Ev A x f) (l : Ev A y g) :
    Ev A (x+y) (fun p => f p + g p) := by
  filter_upwards [h,l] with p a b
  rw [map_add,HahnSeries.coeff_add,a,b]

private theorem Ev.sub (h : Ev A x f) (l : Ev A y g) :
    Ev A (x-y) (fun p => f p - g p) := by
  filter_upwards [h,l] with p a b
  rw [map_sub,HahnSeries.coeff_sub,a,b]

private theorem Ev.neg (h : Ev A x f) : Ev A (-x) (fun p => -f p) := by
  filter_upwards [h] with p a
  rw [map_neg,HahnSeries.coeff_neg,a]

private theorem Ev.const (A : TraceAtlas W) (c : k) :
    Ev A (algebraMap k W.FunctionField c) (fun _ => c) := by
  filter_upwards with p
  rw [(A.F p).commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  simp

private theorem Ev.nonzero (h : Ev A x f) (hn : x ≠ 0) :
    ∀ᶠ p in cofinite, f p ≠ 0 := by
  filter_upwards [h,A.regular x,A.regular x⁻¹] with p a b c
  have e := trace_coeff_zero_mul _ _ b c
  rw [← map_mul,mul_inv_cancel₀ hn,map_one,a] at e
  intro z
  rw [z,zero_mul] at e
  simpa using e

private theorem Ev.div (h : Ev A x f) (l : Ev A y g) (hn : y ≠ 0) :
    Ev A (x/y) (fun p => f p / g p) := by
  filter_upwards [h,l,l.nonzero hn,A.regular (x/y),A.regular y] with p a b c d e
  apply (eq_div_iff c).mpr
  have H := trace_coeff_zero_mul _ _ d e
  rw [← map_mul,div_mul_cancel₀ x hn,a,b] at H
  exact H.symm

private theorem Ev.transfer (B : TraceAtlas W) (h : Ev A x f) : Ev B x f := by
  obtain ⟨P,Q,hn,eq⟩ := trace_formula_fraction W x
  subst x
  filter_upwards [h,trace_formula_nonzero A Q hn,trace_rational_formula A P Q,
    trace_rational_formula B P Q] with p a b c d
  exact (d b).trans ((c b).symm.trans a)

private theorem Ev.negY' (h : Ev A x f) (l : Ev A y g) :
    Ev A ((W.map (algebraMap k W.FunctionField)).toAffine.negY x y)
      (fun p => W.negY (f p) (g p)) :=
  (l.neg.sub ((Ev.const A W.a₁).mul h)).sub (Ev.const A W.a₃)

private theorem Ev.addX' {z : W.FunctionField} {j : W.Point → k}
    (h : Ev A x f) (l : Ev A y g) (r : Ev A z j) :
    Ev A ((W.map (algebraMap k W.FunctionField)).toAffine.addX x y z)
      (fun p => W.addX (f p) (g p) (j p)) := by
  simp only [addX,pow_two]
  exact ((((r.mul r).add ((Ev.const A W.a₁).mul r)).sub (Ev.const A W.a₂)).sub h).sub l

private theorem Ev.addY' {z w : W.FunctionField} {j b : W.Point → k}
    (h : Ev A x f) (l : Ev A y g) (r : Ev A z j) (t : Ev A w b) :
    Ev A ((W.map (algebraMap k W.FunctionField)).toAffine.addY x y z w)
      (fun p => W.addY (f p) (g p) (j p) (b p)) :=
  (h.addX' l t).negY' ((t.mul ((h.addX' l t).sub h)).add r)

private theorem Ev.unique [Infinite W.Point] (h : Ev A x f) (l : Ev A y g)
    (eq : ∀ᶠ p in cofinite, f p = g p) : x = y := by
  apply trace_function_injective A.F A.regular
  apply Germ.coe_eq.mpr
  filter_upwards [h,l,eq] with p a b c
  exact a.trans (c.trans b.symm)

private theorem signedCoords (p : W.Point) (hp : p ≠ 0) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (-s) • p ≠ 0 ∧ affineCoords W ((-s) • p) false = affineCoords W p false ∧
    affineCoords W ((-s) • p) true = if s = 1 then
      W.negY (affineCoords W p false) (affineCoords W p true) else affineCoords W p true := by
  rcases hs with rfl|rfl
  · simp only [neg_smul,one_smul,if_true,neg_ne_zero]
    refine ⟨hp,?_⟩
    cases p with
    | zero => exact (hp rfl).elim
    | some => exact ⟨rfl,rfl⟩
  · norm_num [hp]


theorem entry75PullStepCoordinates [Infinite W.Point]
    (A B : TraceAtlas W) (a : AddMonoid.End W.Point) (n s : ℤ) (hs : s = 1 ∨ s = -1)
    (u v : W.FunctionField →ₐ[k] W.FunctionField)
    (hu : tracePullEval A (a - n • 1) u) (hv : tracePullEval B (a - (n+s) • 1) v)
    (hne : u (traceGenericX W) ≠ traceGenericX W) :
    let D := (W.map (algebraMap k W.FunctionField)).toAffine
    let x := traceGenericX W
    let y := traceGenericY W
    let q := if s = 1 then D.negY x y else y
    let m := (u y - q) / (u x - x)
    v x = D.addX (u x) x m ∧ v y = D.addY (u x) x (u y) m := by
  let P := a - n • (1 : AddMonoid.End W.Point)
  let Q := fun p : W.Point => (-s) • p
  let R := a - (n+s) • (1 : AddMonoid.End W.Point)
  let X := fun p => affineCoords W p false
  let Y := fun p => affineCoords W p true
  let D := (W.map (algebraMap k W.FunctionField)).toAffine
  let x := traceGenericX W
  let y := traceGenericY W
  let q := if s = 1 then D.negY x y else y
  have hx : Ev A x X := (trace_atlas_eval A).mono fun _ h => h.1
  have hy : Ev A y Y := (trace_atlas_eval A).mono fun _ h => h.2
  have hp : ∀ᶠ p : W.Point in cofinite, p ≠ 0 := eventually_cofinite.mpr (by simp)
  have hqx : Ev A x (fun p => X (Q p)) := by
    filter_upwards [hp,hx] with p e h
    exact h.trans (signedCoords p e s hs).2.1.symm
  have hqy : Ev A q (fun p => Y (Q p)) := by
    filter_upwards [hp,hy,hx.negY' hy] with p e h l
    refine Eq.trans ?_ (signedCoords p e s hs).2.2.symm
    by_cases b : s = 1
    · rw [if_pos b]
      unfold q
      rw [if_pos b]
      exact l
    · rw [if_neg b]
      unfold q
      rw [if_neg b]
      exact h
  unfold tracePullEval at hu hv
  have ux : Ev A (u x) (fun p => X (P p)) := hu.mono fun _ h => h.1
  have uy : Ev A (u y) (fun p => Y (P p)) := hu.mono fun _ h => h.2
  have vx : Ev B (v x) (fun p => X (R p)) := hv.mono fun _ h => h.1
  have vy : Ev B (v y) (fun p => Y (R p)) := hv.mono fun _ h => h.2
  have d := ux.sub hqx
  have l := (uy.sub hqy).div d (sub_ne_zero.mpr hne)
  have nz : x ≠ 0 := by
    intro h
    have ox := A.ox
    unfold x at h
    rw [h,map_zero,HahnSeries.order_zero] at ox
    omega
  have hn := ux.nonzero ((map_ne_zero_iff u u.injective).mpr nz)
  have hsum : ∀ᶠ p in cofinite,
      let m := (Y (P p) - Y (Q p)) / (X (P p) - X (Q p))
      X (R p) = W.addX (X (P p)) (X (Q p)) m ∧
      Y (R p) = W.addY (X (P p)) (X (Q p)) (Y (P p)) m := by
    filter_upwards [hp,hn,d.nonzero (sub_ne_zero.mpr hne)] with p hp' h1 h2
    have hx' : affineCoords W (P p) false ≠ affineCoords W (Q p) false := sub_ne_zero.mp h2
    have eq : R p = P p + Q p := by
      have e : R = P + (-s) • (1 : AddMonoid.End W.Point) := by
        unfold R P
        rw [add_zsmul,neg_smul]
        abel
      rw [e]
      rfl
    have hP : P p ≠ 0 := fun e => h1 (by rw [e]; rfl)
    have hQ : Q p ≠ 0 := (signedCoords p hp' s hs).1
    have ne : P p ≠ - Q p := by
      intro e
      apply hx'
      rw [e]
      cases Q p <;> rfl
    have h := trace_slope_ball_sum W (P p) (Q p) hP hQ ne
    dsimp only at h
    rw [slope_of_X_ne hx'] at h
    rw [eq]
    exact h
  exact ⟨(vx.transfer A).unique (ux.addX' hqx l) (hsum.mono fun _ h => h.1),
    (vy.transfer A).unique (ux.addY' hqx uy l) (hsum.mono fun _ h => h.2)⟩

#print axioms entry75PullStepCoordinates
end Q484.JointCrystal
