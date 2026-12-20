import Q484.HeightFull.ChartSlopeCross

namespace Q484.HeightGrid
open Q484.Height Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

structure SlopeDisc (S A X Y ζ : K → K) (B : AddSubgroup K) : Prop where
  nh : (B : Set K) ∈ 𝓝 0
  diff : SigmaDifferenceOn S A B
  odd : ∀ x ∈ B, S (-x) = -S x
  zero : S 0 = 0
  one : HasDerivAt S 1 0
  coord : ∀ x ∈ B, S x ≠ 0 → A x = X x*S x^2
  ds : ∀ x ∈ B, S x ≠ 0 → HasDerivAt S (ζ x*S x) x
  dx : ∀ x ∈ B, S x ≠ 0 → HasDerivAt X (Y x) x
  dy : ∀ x ∈ B, S x ≠ 0 → DifferentiableAt K Y x
  dz : ∀ x ∈ B, S x ≠ 0 → DifferentiableAt K ζ x

def chordSlope (X Y : K → K) (u v : K) : K :=
  open scoped Classical in
  if u = v then deriv Y u / (2*Y u) else (Y u-Y v)/(2*(X u-X v))

def GoodChord (X Y : K → K) (u v : K) : Prop :=
  (u = v → Y u ≠ 0) ∧ (u ≠ v → X u ≠ X v)

variable {S A X Y ζ : K → K} {B : AddSubgroup K}

theorem SlopeDisc.cross (d : SlopeDisc S A X Y ζ B)
    {u v : K} (hu : u ∈ B) (hv : v ∈ B) (su : S u ≠ 0) (sv : S v ≠ 0)
    (suv : S (u+v) ≠ 0) :
    (ζ (u+v)-ζ u-ζ v)*(2*(X u-X v)) = Y u-Y v := by
  refine sigma_chord_cross S X Y ζ B d.nh u v hu hv su sv ?_ (d.ds u hu su)
    (d.ds v hv sv) (d.ds _ (B.add_mem hu hv) suv) (d.dx u hu su) (d.dx v hv sv)
  intro x hx sx y hy sy
  rw [d.diff x hx y hy,d.coord x hx sx,d.coord y hy sy]
  ring

theorem SlopeDisc.add (d : SlopeDisc S A X Y ζ B)
    {u v : K} (hu : u ∈ B) (hv : v ∈ B) (su : S u ≠ 0) (sv : S v ≠ 0)
    (suv : S (u+v) ≠ 0) (good : GoodChord X Y u v) :
    ζ (u+v) = ζ u + ζ v + chordSlope X Y u v := by
  classical
  unfold chordSlope
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl]
    have e := sigma_tangent_cross X Y ζ u _ (d.dx u hu su) (d.dy u hu su).hasDerivAt
      (d.dz u hu su) (d.dz _ (B.add_mem hu hu) suv) (by
        have nh : (B : Set K) ∈ 𝓝 u := by
          have hh := (continuousAt_id.sub_const u).eventually
            (show ∀ᶠ x in 𝓝 (id u - u), x ∈ B by rw [id_eq,sub_self]; exact d.nh)
          filter_upwards [hh] with x hx
          simpa using B.add_mem hx hu
        filter_upwards [nh,(d.ds u hu su).continuousAt.eventually_ne su,
          ((d.ds _ (B.add_mem hu hu) suv).continuousAt.comp
            (continuousAt_const.add continuousAt_id)).eventually_ne suv] with v hv sv sw
        exact d.cross hu hv su sv sw)
    rw [← (eq_div_iff (mul_ne_zero two_ne_zero (good.1 rfl))).mpr e]
    ring
  · rw [ite_eq_right h,← (eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr
      (good.2 h)))).mpr (d.cross hu hv su sv suv)]
    ring

theorem SlopeDisc.cocycle (d : SlopeDisc S A X Y ζ B)
    {u v q s : K} (hu : u ∈ B) (hv : v ∈ B) (hq : q ∈ B)
    (hx : (u+v)/2 ∈ B) (hy : (u-v)/2 ∈ B) (hs : s ≠ 0)
    (su : S u ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (suq : S (u+q) ≠ 0) (svq : S (v+q) ≠ 0)
    (suv : S (u+v) ≠ 0) (st : S (u+v+q) ≠ 0)
    (g : GoodChord X Y u v) (g' : GoodChord X Y (u+v) q) :
    poincareCocycle (fun a => s*S (a+q)/(S a*S q)) u v =
      1 / (s * (-chordSlope X Y u v - chordSlope X Y (u+v) q)) := by
  have h := sigma_three S A ζ B d.nh d.diff d.odd d.zero d.one u v q hx hy hq
    (d.ds u hu su) (d.ds v hv sv) (d.ds q hq sq) (d.ds _ (B.add_mem hu hv) suv)
    (d.ds _ (B.add_mem (B.add_mem hu hv) hq) st)
  have e := poincare_reciprocal S ζ (fun _ => 1) u v q s hs su sv sq suq svq suv st
    one_ne_zero one_ne_zero (by simp) h
  rw [show poincareFrame S q s (fun _ => 1) = (fun a => s*S (a+q)/(S a*S q)) by
    funext a; simp [poincareFrame]] at e
  rw [d.add (B.add_mem hu hv) hq suv sq st g',d.add hu hv su sv suv g] at e
  have t : -chordSlope X Y u v - chordSlope X Y (u+v) q =
      1 / (s * poincareCocycle (fun a => s*S (a+q)/(S a*S q)) u v) := by
    rw [e]
    ring
  rw [t, mul_one_div, ← div_div,div_self hs,one_div,one_div,inv_inv]

end
end Q484.HeightGrid



