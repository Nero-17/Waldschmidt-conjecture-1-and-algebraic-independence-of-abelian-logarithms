import Q484.HeightFull.ChartSlopeCentral
import Q484.Height.BernardiSeriesAdd

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem bernardi_difference_disc [CompleteSpace K]
    (S A X : K → K) (B : AddSubgroup K)
    (P : PowerSeries K) (even : sigmaEven P)
    (values : ∀ x ∈ B, SeriesValue x (bernardiSeries P) (S x))
    (coord : ∀ x ∈ B, x ≠ 0 → SeriesValue x (1+PowerSeries.X^2*P) (x^2*X x))
    (fw : ∀ u ∈ B, ∀ v ∈ B, ReciprocalFactor (bernardiSeries P) u v)
    (unit : ∀ x ∈ B, x ≠ 0 → S x ≠ 0)
    (odd : ∀ x ∈ B, S (-x) = -S x)
    (zero : S 0 = 0) (a0 : A 0 = 1)
    (a : ∀ x ∈ B, x ≠ 0 → A x = X x*S x^2) :
    SigmaDifferenceOn S A B := by
  intro x hx y hy
  by_cases ux : x = 0
  · subst x
    simp [zero,a0,odd y hy,pow_two]
  by_cases uy : y = 0
  · subst y
    simp [zero,a0,pow_two]
  have h := bernardi_series_add even ux uy (unit x hx ux) (unit y hy uy)
    (values x hx) (values y hy) (values _ (B.add_mem hx hy)) (values _ (B.sub_mem hx hy))
    (coord x hx ux) (coord y hy uy) (fw x hx y hy)
  rw [a x hx ux,a y hy uy,(div_eq_iff (mul_ne_zero (pow_ne_zero 2 (unit x hx ux))
    (pow_ne_zero 2 (unit y hy uy)))).mp h]
  ring

theorem SlopeDisc.good {S A X Y ζ : K → K} {B : AddSubgroup K}
    (d : SlopeDisc S A X Y ζ B) (unit : ∀ x ∈ B, x ≠ 0 → S x ≠ 0)
    {u v : K} (hu : u ∈ B) (hv : v ∈ B) (su : S u ≠ 0) (sv : S v ≠ 0)
    (suv : S (u+v) ≠ 0) : GoodChord X Y u v := by
  constructor
  · intro h
    subst v
    have plus : HasDerivAt S (ζ (u+u)*S (u+u)) (u+u+0) := by
      simpa using d.ds _ (B.add_mem hu hu) suv
    have lhs := (plus.comp (0:K) ((hasDerivAt_id' (0:K)).const_add (u+u))).mul d.one
    have sh (f : K → K) (b : K) (h : HasDerivAt f b u) :
        HasDerivAt (fun t => f (u+t)) b 0 := by
      have h' : HasDerivAt f b (u+0) := by simpa using h
      simpa [Function.comp_def] using h'.comp (0:K) ((hasDerivAt_id' (0:K)).const_add u)
    have ds := sh S _ (d.ds _ hu su)
    have rhs := ((sh X _ (d.dx _ hu su)).const_sub (X u)).mul
      ((ds.pow 2).mul_const (S u^2))
    have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [d.nh,ds.continuousAt.eventually_ne (by simpa using su)] with t ht st
      have e := d.diff _ (B.add_mem hu ht) u hu
      rw [d.coord _ (B.add_mem hu ht) st,d.coord u hu su,show u+t+u=u+u+t by ring,
        show u+t-u=t by ring] at e
      change S (u+u+t)*S t = (X u-X (u+t))*(S (u+t)^2*S u^2)
      rw [e]
      ring))
    intro he
    simp [he,d.zero] at eq
    exact suv eq
  · intro h he
    have e := d.diff u hu v hv
    rw [d.coord u hu su,d.coord v hv sv,he] at e
    apply mul_ne_zero suv (unit _ (B.sub_mem hu hv) (sub_ne_zero.mpr h))
    rw [e]
    ring

end
end Q484.HeightGrid
