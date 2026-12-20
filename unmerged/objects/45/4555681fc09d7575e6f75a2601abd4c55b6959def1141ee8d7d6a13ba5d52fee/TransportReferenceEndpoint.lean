import Q484.CrystalFull.TransportLiftSquareSource
import Q484.CrystalFull.TransportAvoidKernelChartAction
import Q484.CrystalFull.TransportLiftSquareFractionBase
import Q484.CrystalFull.TransportPlanePolynomial
import Q484.CrystalFull.TransportIntegralInjectAway
import Q484.CrystalFull.TransportAvoidKernelMarkedChart
import Q484.CrystalFull.TransportIntegralInjectAffine
import Q484.CrystalFull.TransportVerticalReference
import Q484.CrystalFull.TransportSourceOver
namespace Q484.Crystal
universe u
variable {R S k U X : Type u} [CommRing R] [CommRing S] [Field k] [CommRing U] [CommRing X]
  [Algebra R S] [Algebra R U] [Algebra S X]
set_option maxHeartbeats 1500000
theorem transport_vertical_chart_extend (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra (W.map (algebraMap R S)).CoordinateRing X]
    [IsScalarTower S (W.map (algebraMap R S)).CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    [IsLocalization.Away ((traceCurveExtension W S).affine d) X]
    (ρ : S →+* k) (f : U →+* k)
    (hf : ∀ z, f (algebraMap R U z) = ρ (algebraMap R S z))
    (j : U →+* X) (hj : ∀ z, j (algebraMap W.CoordinateRing U z) =
      algebraMap (W.map (algebraMap R S)).CoordinateRing X ((traceCurveExtension W S).affine z)) :
    ∃ g : X →+* k, (∀ a, g (algebraMap S X a) = ρ a) ∧ ∀ z, g (j z) = f z := by
  letI : Algebra S k := ρ.toAlgebra
  letI : Algebra R k := (ρ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p : U →ₐ[R] k := { f with commutes' := hf }
  let V := W.map (algebraMap R S)
  obtain ⟨a,ha⟩ := transport_source_affine (S := S) W
    (IsScalarTower.toAlgHom R W.CoordinateRing U) p
  have unit : IsUnit (a ((traceCurveExtension W S).affine d)) := by
    rw [ha]
    exact (IsLocalization.Away.algebraMap_isUnit d (S := U)).map p
  let g : X →ₐ[S] k := IsLocalization.Away.liftAlgHom _ unit
  have base (z : V.CoordinateRing) : g (algebraMap V.CoordinateRing X z) = a z := by
    exact IsLocalization.Away.lift_eq _ (show IsUnit (a.toRingHom ((traceCurveExtension W S).affine d)) from unit) z
  refine ⟨g.toRingHom,fun z => g.commutes z,?_⟩
  have eq : g.toRingHom.comp j = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change g (j (algebraMap W.CoordinateRing U z)) = f _
    rw [hj,base,ha]
    rfl
  exact fun z => DFunLike.congr_fun eq z
#print axioms transport_vertical_chart_extend
theorem transport_vertical_chart_descend (W : WeierstrassCurve.Affine R)
    (V : WeierstrassCurve.Affine S) (eq : W.map (algebraMap R S) = V)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra V.CoordinateRing X] [IsScalarTower S V.CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (D : V.CoordinateRing) [IsLocalization.Away D X]
    (hd : (traceCurveExtension W S).affine d ≍ D)
    (ρ : S →+* k) (j : U →+* X)
    (hj : ∀ z, j (algebraMap W.CoordinateRing U z) =
      algebraMap V.CoordinateRing X (eq ▸ (traceCurveExtension W S).affine z))
    (l : W.CoordinateRing →ₐ[R] U) (m : V.CoordinateRing →ₐ[S] X)
    (hx : j (l (traceFrobX W)) = m (traceFrobX V))
    (hy : j (l (traceFrobY W)) = m (traceFrobY V))
    (c : R) (E : WeierstrassCurve k) (β : E.toAffine.Point → E.toAffine.Point)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY V X + algebraMap S X (algebraMap R S c) else pdLocX V X)
      (fun b => if b then m (traceFrobY V) + algebraMap S X (algebraMap R S c) else m (traceFrobX V))
      E E β) :
    TraceChartAction (ρ.comp (algebraMap R S))
      (fun b => if b then pdLocY W U + algebraMap R U c else pdLocX W U)
      (fun b => if b then l (traceFrobY W) + algebraMap R U c else l (traceFrobX W))
      E E β := by
  subst V
  obtain rfl := eq_of_heq hd
  let f := traceCurveExtension W S
  intro P hp h hc hs
  obtain ⟨g,gc,gh⟩ := transport_vertical_chart_extend W d ρ h hc j hj
  have x : j (pdLocX W U) = pdLocX (W.map (algebraMap R S)) X :=
    (hj _).trans (congrArg (algebraMap (W.map (algebraMap R S)).CoordinateRing X) f.x)
  have y : j (pdLocY W U) = pdLocY (W.map (algebraMap R S)) X :=
    (hj _).trans (congrArg (algebraMap (W.map (algebraMap R S)).CoordinateRing X) f.y)
  have v := act P hp g gc (by
    funext b
    rw [← hs]
    cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
      ← x,← y,map_add,gh,gc,hc,RingHom.comp_apply])
  refine ⟨v.1,?_⟩
  rw [← v.2]
  funext b
  cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
    ← hx,← hy,map_add,gh,gc,hc,RingHom.comp_apply]

#print axioms transport_vertical_chart_descend
end Q484.Crystal
namespace Q484.Crystal
universe u
variable {R S k U X : Type u} [CommRing R] [CommRing S] [Field k] [CommRing U] [CommRing X]
  [Algebra R S] [Algebra R U] [Algebra S X]
set_option maxHeartbeats 1500000
theorem transport_vertical_chart_fields (W : WeierstrassCurve.Affine R)
    (V : WeierstrassCurve.Affine S) (eq : W.map (algebraMap R S) = V)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra V.CoordinateRing X] [IsScalarTower S V.CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (D : V.CoordinateRing) [IsLocalization.Away D X]
    (hd : (traceCurveExtension W S).affine d ≍ D)
    (ρ : S →+* k)
    (l : W.CoordinateRing →ₐ[R] U) (m : V.CoordinateRing →ₐ[S] X)
    {M : Type*} [Field M] (i : U →+* M) (I : X →+* M) (inj : Function.Injective I)
    (base : ∀ z, i (algebraMap W.CoordinateRing U z) =
      I (algebraMap V.CoordinateRing X (eq ▸ (traceCurveExtension W S).affine z)))
    (hx : i (l (traceFrobX W)) = I (m (traceFrobX V)))
    (hy : i (l (traceFrobY W)) = I (m (traceFrobY V)))
    (c : R) (E : WeierstrassCurve k) (β : E.toAffine.Point → E.toAffine.Point)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY V X + algebraMap S X (algebraMap R S c) else pdLocX V X)
      (fun b => if b then m (traceFrobY V) + algebraMap S X (algebraMap R S c) else m (traceFrobX V))
      E E β) :
    TraceChartAction (ρ.comp (algebraMap R S))
      (fun b => if b then pdLocY W U + algebraMap R U c else pdLocX W U)
      (fun b => if b then l (traceFrobY W) + algebraMap R U c else l (traceFrobX W))
      E E β := by
  subst V
  obtain rfl := eq_of_heq hd
  obtain ⟨j,hj,_⟩ := transport_fraction_base (S := S) (U := U) (X := X)
    (traceCurveExtension W S).affine d _ rfl
  have he : I.comp j = i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change I (j (algebraMap W.CoordinateRing U z)) = i _
    rw [hj,base]
  have pull (z : U) : I (j z) = i z := DFunLike.congr_fun he z
  exact transport_vertical_chart_descend W _ rfl d _ HEq.rfl ρ j hj l m
    (inj ((pull _).trans hx)) (inj ((pull _).trans hy)) c E β act
#print axioms transport_vertical_chart_fields
end Q484.Crystal
namespace Q484.Crystal
universe u
open MvPolynomial
variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 1400000
theorem transport_vertical_chart_clear
    (clear : ∀ s : S, ∃ r t : R, r ≠ 0 ∧ algebraMap R S r * s = algebraMap R S t)
    (W : WeierstrassCurve.Affine R) :
    let V := W.map (algebraMap R S)
    let j := (traceCurveExtension W S).affine
    ∀ z : V.CoordinateRing, ∃ r : R, r ≠ 0 ∧ ∃ w, algebraMap R V.CoordinateRing r * z = j w := by
  intro V j z
  obtain ⟨P,rfl⟩ := transport_plane_affine V z
  change ∃ r : R, r ≠ 0 ∧ ∃ w, algebraMap R V.CoordinateRing r *
    aeval ![traceFrobX V,traceFrobY V] P = j w
  induction P using MvPolynomial.induction_on with
  | C s =>
    obtain ⟨r,t,hr,ht⟩ := clear s
    refine ⟨r,hr,algebraMap R W.CoordinateRing t,?_⟩
    rw [aeval_C,j.commutes,IsScalarTower.algebraMap_apply R S V.CoordinateRing,
      IsScalarTower.algebraMap_apply R S V.CoordinateRing,← map_mul,ht]
  | add f g hf hg =>
    obtain ⟨r,hr,a,ha⟩ := hf
    obtain ⟨s,hs,b,hb⟩ := hg
    refine ⟨r*s,mul_ne_zero hr hs,algebraMap R W.CoordinateRing s*a+
      algebraMap R W.CoordinateRing r*b,?_⟩
    rw [map_add,map_mul,map_add,map_mul,map_mul,j.commutes,j.commutes,← ha,← hb]
    ring
  | mul_X f i hf =>
    obtain ⟨r,hr,a,ha⟩ := hf
    refine ⟨r,hr,a*(![traceFrobX W,traceFrobY W] i),?_⟩
    rw [map_mul,aeval_X,← mul_assoc,ha,map_mul]
    apply congrArg (j a * ·)
    fin_cases i
    · exact (traceCurveExtension W S).x.symm
    · exact (traceCurveExtension W S).y.symm
#print axioms transport_vertical_chart_clear
end Q484.Crystal
namespace Q484.Crystal
universe u
variable {R S U M : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [CommRing U] [Algebra R U] [Field M] [Algebra R M] [Algebra S M]
set_option maxHeartbeats 2200000

theorem transport_vertical_chart_enlarge
    (tower : ∀ r, algebraMap R M r = algebraMap S M (algebraMap R S r))
    (finj : Function.Injective (algebraMap R M))
    (clear : ∀ s : S, ∃ r t : R, r ≠ 0 ∧ algebraMap R S r * s = algebraMap R S t)
    (W : WeierstrassCurve.Affine R) [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (F : U →ₐ[R] M) (inj : Function.Injective (F.toRingHom.comp (algebraMap W.CoordinateRing U))) :
    let V := W.map (algebraMap R S)
    let e := (traceCurveExtension W S).affine d
    let X := Localization.Away e
    ∃ (j : U →+* X) (I : X →ₐ[S] M), Function.Injective I ∧
      (∀ z, j (algebraMap W.CoordinateRing U z) =
        algebraMap V.CoordinateRing X ((traceCurveExtension W S).affine z)) ∧
      ∀ z, I (j z) = F z := by
  intro V e X
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_eq tower
  obtain ⟨a,ha⟩ := transport_source_affine (S := S) W
    (IsScalarTower.toAlgHom R W.CoordinateRing U) F
  have ia : Function.Injective a := by
    apply (injective_iff_map_eq_zero a).mpr
    intro z hz
    obtain ⟨r,hr,w,hw⟩ := transport_vertical_chart_clear clear W z
    have h := congrArg a hw
    rw [map_mul,hz,mul_zero,ha] at h
    have hw0 : w = 0 := inj (h.symm.trans (map_zero _).symm)
    rw [hw0,map_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (by
      rw [IsScalarTower.algebraMap_apply R S V.CoordinateRing]
      intro h0
      have e0 := congrArg a h0
      rw [a.commutes,map_zero,← IsScalarTower.algebraMap_apply R S M] at e0
      exact hr (finj (e0.trans (map_zero _).symm)))
  have ne : a e ≠ 0 := by
    unfold e
    rw [ha]
    exact ((IsLocalization.Away.algebraMap_isUnit d (S := U)).map F).ne_zero
  obtain ⟨I,iI,hI⟩ := transport_integral_away a ia e ne X
  obtain ⟨j,hj,_⟩ := transport_fraction_base (S := S) (U := U) (X := X)
    (traceCurveExtension W S).affine d e rfl
  refine ⟨j,I,iI,hj,?_⟩
  have eq : I.toRingHom.comp j = F.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change I (j (algebraMap W.CoordinateRing U z)) = F _
    rw [hj,hI,ha]
    rfl
  exact fun z => DFunLike.congr_fun eq z
#print axioms transport_vertical_chart_enlarge
end Q484.Crystal
namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 2600000
theorem transport_vertical_small_chart {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [Algebra O E.toAffine.FunctionField]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : tracePullEval A (a^n) p)
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R O]
    [Algebra R E.toAffine.FunctionField] (tower : ∀ z, algebraMap R E.toAffine.FunctionField z = algebraMap O E.toAffine.FunctionField (algebraMap R O z))
    (finj : Function.Injective (algebraMap R E.toAffine.FunctionField))
    (clear : ∀ s : O, ∃ r t : R, r ≠ 0 ∧ algebraMap R O r * s = algebraMap R O t)
    (fc : ∀ i, algebraMap O E.toAffine.FunctionField i = algebraMap F E.toAffine.FunctionField (algebraMap O F i))
    (B : WeierstrassCurve.Affine R) {L : Type u} [CommRing L] [Algebra R L]
    [Algebra B.CoordinateRing L] [IsScalarTower R B.CoordinateRing L]
    (d : B.CoordinateRing) [IsLocalization.Away d L]
    (l : B.CoordinateRing →ₐ[R] L)
    (jU : L →ₐ[R] E.toAffine.FunctionField)
    (inj : Function.Injective (jU.toRingHom.comp (algebraMap B.CoordinateRing L)))
    (c : R)
    (hx : jU (pdLocX B L) = traceGenericX E.toAffine)
    (hy : jU (pdLocY B L) = traceGenericY E.toAffine -
      algebraMap F E.toAffine.FunctionField (algebraMap O F (algebraMap R O c)))
    (hu : jU (l (traceFrobX B)) = p (jU (pdLocX B L)))
    (hv : jU (l (traceFrobY B)) = p (jU (pdLocY B L))) :
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B L + algebraMap R L c else pdLocX B L)
      (fun b => if b then l (traceFrobY B) + algebraMap R L c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point) := by
  letI := trace_residue_closed O
  obtain ⟨ar,h⟩ := transport_vertical_marked O E D a β T g rat ne red sur spec comm
  obtain ⟨U,gen,sp⟩ := h n
  obtain ⟨j,I,ii,hj,hi⟩ := transport_vertical_chart_enlarge (S := ↥O) tower finj clear B d jU inj
  let X := Localization.Away ((traceCurveExtension B O).affine d)
  have act := transport_vertical_chart_of_embedding (O := ↥O) (algebraMap O F) (residue O) A (a^n)
    p hp U gen (β^n) sp red sur ar (comm n) W ge gd I ii (fun z => (I.commutes z).trans (fc z))
    (algebraMap R O c) (j (pdLocX B L)) (j (pdLocY B L)) (j (l (traceFrobX B))) (j (l (traceFrobY B)))
    ((hi _).trans hx) ((hi _).trans hy) (by rw [hi,hu,hx]) (by rw [hi,hv,hy,map_sub,p.commutes])
  intro P hp' f hf hs
  obtain ⟨q,qc,qj⟩ := transport_vertical_chart_extend (S := ↥O) B d (residue O) f hf j hj
  have v := act P hp' q qc (by
    funext b
    rw [← hs]
    cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
      map_add,qj,qc,hf,RingHom.comp_apply])
  refine ⟨v.1,?_⟩
  rw [← v.2]
  funext b
  cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
    map_add,qj,qc,hf,RingHom.comp_apply]
#print axioms transport_vertical_small_chart
end Q484.Crystal
namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency true
theorem transport_vertical_small_chosen {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    [DecidableEq E.toAffine.FunctionField]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : tracePullEval A (a^n) p)
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R O] [Algebra R F] [IsFractionRing R F]
    (tower : ∀ r, algebraMap R F r = algebraMap O F (algebraMap R O r))
    (B : WeierstrassCurve.Affine R) (d : B.CoordinateRing) (c : R)
    (m : (B.map (algebraMap R F)).FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u₀ : (B.map (algebraMap R F)).FunctionField →ₐ[F] (B.map (algebraMap R F)).FunctionField)
    (hx : m (traceGenericX (B.map (algebraMap R F))) = traceGenericX E.toAffine)
    (hy : m (traceGenericY (B.map (algebraMap R F))) = traceGenericY E.toAffine -
      algebraMap F E.toAffine.FunctionField (algebraMap R F c))
    (co : p.comp m.toAlgHom = m.toAlgHom.comp u₀)
    {U : Type u} [CommRing U] [Algebra R U] [Algebra B.CoordinateRing U]
    [IsScalarTower R B.CoordinateRing U] [IsLocalization.Away d U]
    (l : B.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] (B.map (algebraMap R F)).FunctionField)
    (_inj : Function.Injective j)
    (hjf : ∀ x, j (l x) = u₀ (algebraMap (B.map (algebraMap R F)).CoordinateRing
      (B.map (algebraMap R F)).FunctionField ((traceCurveExtension B F).affine x)))
    (hj : ∀ x, j (algebraMap B.CoordinateRing U x) =
      algebraMap (B.map (algebraMap R F)).CoordinateRing (B.map (algebraMap R F)).FunctionField
        ((traceCurveExtension B F).affine x)) :
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B U + algebraMap R U c else pdLocX B U)
      (fun b => if b then l (traceFrobY B) + algebraMap R U c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point) := by
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : Algebra R E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap R F)).toAlgebra
  let jU : U →ₐ[R] E.toAffine.FunctionField :=
    { m.toAlgHom.toRingHom.comp j.toRingHom with
      commutes' := fun r => by
        change m (j (algebraMap R U r)) = _
        rw [j.commutes]
        exact m.commutes (algebraMap R F r) }
  have clear : ∀ s : O, ∃ r t : R, r ≠ 0 ∧ algebraMap R O r * s = algebraMap R O t := by
    intro s
    obtain ⟨t,r,hr,h⟩ := IsFractionRing.div_surjective R (algebraMap O F s)
    have hr' := nonZeroDivisors.ne_zero hr
    refine ⟨r,t,hr',?_⟩
    apply IsFractionRing.injective (↥O) F
    rw [map_mul,←tower,←tower,←h,mul_div_cancel₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hr')]
  let i := j.comp (IsScalarTower.toAlgHom R B.CoordinateRing U)
  obtain ⟨i',inj',hx',hy',_⟩ := transport_integral_affine_range (K:=F) B (fun _ => rfl)
  have ix : i (traceFrobX B) = traceGenericX (B.map (algebraMap R F)) := by
    change j (algebraMap B.CoordinateRing U _) = _
    rw [hj,(traceCurveExtension B F).x]
    rfl
  have iy : i (traceFrobY B) = traceGenericY (B.map (algebraMap R F)) := by
    change j (algebraMap B.CoordinateRing U _) = _
    rw [hj,(traceCurveExtension B F).y]
    rfl
  have ii : Function.Injective i := by
    rw [trace_transport_u_ext B i i' (ix.trans hx'.symm) (iy.trans hy'.symm)]
    exact inj'
  have val (z : B.CoordinateRing) : jU (l z) = p (jU (algebraMap B.CoordinateRing U z)) := by
    change m (j (l z)) = p (m (j (algebraMap B.CoordinateRing U z)))
    rw [hjf,hj]
    exact (DFunLike.congr_fun co _).symm
  rw [tower] at hy
  exact transport_vertical_small_chart (R := R) (L := U) O E D a β T g rat ne red sur spec comm n A p hp W ge gd
    (fun r => congrArg (algebraMap F E.toAffine.FunctionField) (tower r))
    ((algebraMap F E.toAffine.FunctionField).injective.comp (IsFractionRing.injective R F))
    clear (fun _ => rfl) B d l jU (m.injective.comp ii) c
    ((congrArg m ix).trans hx) ((congrArg m iy).trans hy) (val _) (val _)
#print axioms transport_vertical_small_chosen
end Q484.Crystal
namespace Q484.Crystal
universe u
variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
set_option maxHeartbeats 2000000

theorem transport_vertical_reference_cast {D Y : WeierstrassCurve F}
    (h : D = Y) (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    {n : ℕ} (given :
      letI : Algebra O D.toAffine.FunctionField :=
        ((algebraMap F D.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
      let X := traceGenericX D.toAffine
      let Z := traceGenericY D.toAffine
      ∃ d e b, TransportReferenceIntegral O X Z (v X) (v Z) d e b n) :
    letI : Algebra O Y.toAffine.FunctionField :=
      ((algebraMap F Y.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let X := traceGenericX Y.toAffine
    let Z := traceGenericY Y.toAffine
    ∃ d e b, TransportReferenceIntegral O X Z
      (transportPullCast h v X) (transportPullCast h v Z) d e b n := by
  subst Y
  exact given

theorem transport_vertical_reference_after {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y)
    {d e b : E.toAffine.FunctionField} {n : ℕ}
    (given :
      letI : Algebra O E.toAffine.FunctionField :=
        ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
      TransportReferenceIntegral O x y (u x) (u y) d e b n) :
    letI : Algebra O Y.toAffine.FunctionField :=
      ((algebraMap F Y.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    let X := traceGenericX Y.toAffine
    let Z := traceGenericY Y.toAffine
    ∃ d e b, TransportReferenceIntegral O X Z
      (transportPullCast h v X) (transportPullCast h v Z) d e b n := by
  apply transport_vertical_reference_cast (O:=O) (n:=n) h v
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  letI : Algebra O D.toAffine.FunctionField :=
    ((algebraMap F D.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  let g : E.toAffine.FunctionField →ₐ[O] D.toAffine.FunctionField :=
    { f.symm.toAlgHom.toRingHom with
      commutes' := fun z => f.symm.commutes (algebraMap O F z) }
  have eq (z : D.toAffine.FunctionField) : g (u (f z)) = v z := by
    change f.symm (u (f z)) = v z
    apply f.injective
    rw [AlgEquiv.apply_symm_apply]
    exact DFunLike.congr_fun comm z
  have inv (z : D.toAffine.FunctionField) : g (f z) = z := f.symm_apply_apply z
  subst x y
  have H := transport_vertical_reference_map g given
  rw [eq,eq,inv,inv] at H
  exact ⟨_,_,_,H⟩
#print axioms transport_vertical_reference_after
end Q484.Crystal

namespace Q484.Crystal
universe u
variable {O F : Type u} [CommRing O] [Field F] [Algebra O F]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000

noncomputable def transportVerticalCastMap {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField) :
    Y.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField := by
  subst Y
  exact f

theorem transport_vertical_chosen_coords {E D Y : WeierstrassCurve F}
    (h : D = Y) (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y) :
    let m := transportVerticalCastMap h f
    m (traceGenericX Y.toAffine) = x ∧ m (traceGenericY Y.toAffine) = y ∧
    u.comp m.toAlgHom = m.toAlgHom.comp (transportPullCast h v) := by
  subst Y
  exact ⟨hx,hy,comm⟩

private theorem vertical_maps_core (W : WeierstrassCurve.Affine O)
    {M N : Type u} [Field M] [Field N] [Algebra O M] [Algebra O N]
    [Algebra F M] [Algebra F N] (l : M →ₐ[O] N) (u : M →ₐ[F] M) (V : N →ₐ[F] N)
    {x y d e b : M} {X Z : N} {n : ℕ}
    (lx : l x = X) (ly : l y = Z)
    (lcx : l (u x) = V X) (lcy : l (u y) = V Z) :
    TransportReferenceIntegral O x y (u x) (u y) d e b n →
    ∀ (B : pdInfinityRing W) (L R : W.CoordinateRing)
      (i : W.CoordinateRing →ₐ[O] M)
      (g : pdInfinityRing W →ₐ[O] M)
      (j : pdAffineIntersection W →ₐ[O] M),
    (∀ a, j (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) →
    i (traceFrobX W) = x → i (traceFrobY W) = y →
    g (traceFrobT W) = x/y → g (traceFrobZ W) = y⁻¹ →
    g B = b → i L = e → i R = d →
    ∃ (I : W.CoordinateRing →ₐ[O] N)
      (G : pdInfinityRing W →ₐ[O] N)
      (J : pdAffineIntersection W →ₐ[O] N),
    TransportReferenceIntegral O X Z (V X) (V Z) (l d) (l e) (l b) n ∧
    (∀ a, J (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = I a) ∧
    I (traceFrobX W) = X ∧ I (traceFrobY W) = Z ∧
    G (traceFrobT W) = X/Z ∧ G (traceFrobZ W) = Z⁻¹ ∧
    G B = l b ∧ I L = l e ∧ I R = l d ∧
    (∀ a, I a = l (i a)) ∧ (∀ a, G a = l (g a)) ∧ ∀ a, J a = l (j a) := by
  intro given B L R i g j ia ix iy gt gz gb il ir
  have H := transport_vertical_reference_map l given
  rw [lcx,lcy,lx,ly] at H
  refine ⟨l.comp i,l.comp g,l.comp j,H,fun a => congrArg l (ia a),
    (congrArg l ix).trans lx,(congrArg l iy).trans ly,?_,?_,congrArg l gb,
    congrArg l il,congrArg l ir,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · rw [AlgHom.comp_apply,gt,map_div₀,lx,ly]
  · rw [AlgHom.comp_apply,gz,map_inv₀,ly]

theorem transport_vertical_reference_chosen (W : WeierstrassCurve.Affine O)
    {E D : WeierstrassCurve F} (h : D = W.map (algebraMap O F))
    (f : D.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (v : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
    (comm : u.comp f.toAlgHom = f.toAlgHom.comp v)
    {x y : E.toAffine.FunctionField}
    (hx : f (traceGenericX D.toAffine) = x) (hy : f (traceGenericY D.toAffine) = y)
    {d e b : E.toAffine.FunctionField} {n : ℕ} :
    letI : Algebra O E.toAffine.FunctionField :=
      ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
    TransportReferenceIntegral O x y (u x) (u y) d e b n →
    ∀ (B : pdInfinityRing W) (L R : W.CoordinateRing)
      (i : W.CoordinateRing →ₐ[O] E.toAffine.FunctionField)
      (g : pdInfinityRing W →ₐ[O] E.toAffine.FunctionField)
      (j : pdAffineIntersection W →ₐ[O] E.toAffine.FunctionField),
    (∀ a, j (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) →
    i (traceFrobX W) = x → i (traceFrobY W) = y →
    g (traceFrobT W) = x/y → g (traceFrobZ W) = y⁻¹ →
    g B = b → i L = e → i R = d →
    let Y := W.map (algebraMap O F)
    let X := traceGenericX Y
    let Z := traceGenericY Y
    let V := transportPullCast h v
    let m := (transportVerticalCastMap h f).symm
    ∃ (I : W.CoordinateRing →ₐ[O] Y.FunctionField)
      (G : pdInfinityRing W →ₐ[O] Y.FunctionField)
      (J : pdAffineIntersection W →ₐ[O] Y.FunctionField),
    TransportReferenceIntegral O X Z (V X) (V Z) (m d) (m e) (m b) n ∧
    (∀ a, J (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = I a) ∧
    I (traceFrobX W) = X ∧ I (traceFrobY W) = Z ∧
    G (traceFrobT W) = X/Z ∧ G (traceFrobZ W) = Z⁻¹ ∧
    G B = m b ∧ I L = m e ∧ I R = m d ∧
    (∀ a, I a = m (i a)) ∧ (∀ a, G a = m (g a)) ∧ ∀ a, J a = m (j a) := by
  intro given B L R i g j ia ix iy gt gz gb il ir Y X Z V m
  letI : Algebra O E.toAffine.FunctionField :=
    ((algebraMap F E.toAffine.FunctionField).comp (algebraMap O F)).toAlgebra
  obtain ⟨ex,ey,ec⟩ := transport_vertical_chosen_coords h f u v comm hx hy
  let l : E.toAffine.FunctionField →ₐ[O] Y.FunctionField :=
    { m.toAlgHom.toRingHom with commutes' := fun z => m.commutes (algebraMap O F z) }
  have lx : l x = X := (congrArg m ex.symm).trans (m.apply_symm_apply X)
  have ly : l y = Z := (congrArg m ey.symm).trans (m.apply_symm_apply Z)
  have lc (t : Y.FunctionField) : l (u (m.symm t)) = V t := by
    apply m.symm.injective
    change m.symm (m _) = _
    rw [AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun ec t
  have lcx : l (u x) = V X := by rw [← ex]; exact lc X
  have lcy : l (u y) = V Z := by rw [← ey]; exact lc Z
  exact vertical_maps_core W l u V lx ly lcx lcy given B L R i g j ia ix iy gt gz gb il ir
#print axioms transport_vertical_reference_chosen
end Q484.Crystal

namespace Q484.Crystal
universe u
open Q484.CrystalFull Filter IsLocalRing
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
theorem transport_vertical_reference_endpoint {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (E : WeierstrassCurve F) [E.IsElliptic] (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    [DecidableEq E.toAffine.FunctionField]
    (a : AddMonoid.End E.toAffine.Point) (β : AddMonoid.End D.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool F) (g : represents E T a)
    (rat : TraceRationalMap β) (ne : β ≠ 0)
    (red : E.toAffine.Point →+ D.toAffine.Point) (sur : Function.Surjective red)
    (spec : TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red)
    (comm : ∀ n : ℕ, ∀ x, red ((a^n) x) = (β^n) (red x))
    (n : ℕ) (A : TraceAtlas E.toAffine)
    (p : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (hp : tracePullEval A (a^n) p)
    (W : WeierstrassCurve O) (ge : W.map (algebraMap O F) = E) (gd : W.map (residue O) = D)
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R O] [Algebra R F] [IsFractionRing R F]
    (tower : ∀ r, algebraMap R F r = algebraMap O F (algebraMap R O r))
    (B : WeierstrassCurve.Affine R) (d : B.CoordinateRing) (c : R)
    (m : (B.map (algebraMap R F)).FunctionField ≃ₐ[F] E.toAffine.FunctionField)
    (u₀ : (B.map (algebraMap R F)).FunctionField →ₐ[F] (B.map (algebraMap R F)).FunctionField)
    (hx : m (traceGenericX (B.map (algebraMap R F))) = traceGenericX E.toAffine)
    (hy : m (traceGenericY (B.map (algebraMap R F))) = traceGenericY E.toAffine -
      algebraMap F E.toAffine.FunctionField (algebraMap R F c))
    (co : p.comp m.toAlgHom = m.toAlgHom.comp u₀)
    (b : pdInfinityRing B) (e : B.CoordinateRing) (hm : ℕ) :
    letI : Algebra R E.toAffine.FunctionField :=
      ((algebraMap F E.toAffine.FunctionField).comp (algebraMap R F)).toAlgebra
    let x := traceGenericX E.toAffine
    let y := traceGenericY E.toAffine - algebraMap F E.toAffine.FunctionField (algebraMap R F c)
    ∀ (i : B.CoordinateRing →ₐ[R] E.toAffine.FunctionField)
      (k : pdInfinityRing B →ₐ[R] E.toAffine.FunctionField)
      (j : pdAffineIntersection B →ₐ[R] E.toAffine.FunctionField),
    (∀ a, j (algebraMap B.CoordinateRing (pdAffineIntersection B) a) = i a) →
    i (traceFrobX B) = x → i (traceFrobY B) = y →
    k (traceFrobT B) = x/y → k (traceFrobZ B) = y⁻¹ →
    TransportReferenceIntegral R x y (p x) (p y) (i d) (i e) (k b) hm →
    let Y := B.map (algebraMap R F)
    let X := traceGenericX Y
    let Z := traceGenericY Y
    Z ≠ 0 ∧ ∃ (I : B.CoordinateRing →ₐ[R] Y.FunctionField)
      (G : pdInfinityRing B →ₐ[R] Y.FunctionField)
      (J : pdAffineIntersection B →ₐ[R] Y.FunctionField),
    (∀ a, J (algebraMap B.CoordinateRing (pdAffineIntersection B) a) = I a) ∧
    I (traceFrobX B) = X ∧ I (traceFrobY B) = Z ∧
    G (traceFrobT B) = X/Z ∧ G (traceFrobZ B) = Z⁻¹ ∧
    TransportReferenceIntegral R X Z (u₀ X) (u₀ Z) (I d) (I e) (G b) hm ∧
    (∀ {U : Type u} [CommRing U] [Algebra R U] [Algebra B.CoordinateRing U]
    [IsScalarTower R B.CoordinateRing U] [IsLocalization.Away d U]
    (l : B.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] (B.map (algebraMap R F)).FunctionField)
    (_inj : Function.Injective j)
    (hjf : ∀ x, j (l x) = u₀ (algebraMap (B.map (algebraMap R F)).CoordinateRing
      (B.map (algebraMap R F)).FunctionField ((traceCurveExtension B F).affine x)))
    (hj : ∀ x, j (algebraMap B.CoordinateRing U x) =
      algebraMap (B.map (algebraMap R F)).CoordinateRing (B.map (algebraMap R F)).FunctionField
        ((traceCurveExtension B F).affine x)),
    TraceChartAction ((residue O).comp (algebraMap R O))
      (fun b => if b then pdLocY B U + algebraMap R U c else pdLocX B U)
      (fun b => if b then l (traceFrobY B) + algebraMap R U c else l (traceFrobX B))
      D D (β^n : AddMonoid.End D.toAffine.Point)) := by
  intro x y i k j ia ix iy it iz given Y X Z
  obtain ⟨I,G,J,h,ha,hx',hy',ht,hz,hb,he,hd,_⟩ :=
    transport_vertical_reference_chosen B (D := Y) (E := E) rfl m p u₀ co hx hy given b e d i k j ia ix iy it iz rfl rfl rfl
  refine ⟨?_,I,G,J,ha,hx',hy',ht,hz,?_,?_⟩
  · have hz' := (IsLocalization.Away.algebraMap_isUnit (traceFrobY B)
      (S := pdAffineIntersection B)).map J
    rw [ha,hy'] at hz'
    exact hz'.ne_zero
  · rw [hd,he,hb]
    exact h
  · intro U _ _ _ _ _ l j' inj hjf hj
    exact transport_vertical_small_chosen (R := R) O E D a β T g rat ne red sur spec comm n A p hp W ge gd
      tower B d c m u₀ hx hy co l j' inj hjf hj
#print axioms transport_vertical_reference_endpoint
end Q484.Crystal