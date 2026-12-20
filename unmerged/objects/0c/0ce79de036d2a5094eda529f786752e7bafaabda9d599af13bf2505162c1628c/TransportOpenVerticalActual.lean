import Q484.CrystalFull.TransportOpenVerticalArm
import Q484.Crystal.TraceConstant
namespace Q484.Crystal
open IsLocalRing
universe u
def TransportOpenVerticalSmall {O k M K F : Type u} [CommRing O] [Field k] [Algebra O k]
    [Field M] [Field K] [Algebra O M] [Algebra k K] [Field F] [Algebra F M]
    (W : WeierstrassCurve.Affine O) (x y : M) (s t : K)
    (f : Algebra.adjoin O ({x,y} : Set M) →+* Algebra.adjoin k ({s,t} : Set K))
    (g : Algebra.adjoin O ({x/y,y⁻¹} : Set M) →+* Algebra.adjoin k ({s/t,t⁻¹} : Set K)) : Prop :=
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
      ∀ {l : Type u} [Field l] [Algebra l k] [Algebra l K] [IsScalarTower l k K]
        (A : Subring O) [Algebra A l] (X : WeierstrassCurve.Affine A),
        X.map (algebraMap A O) = W →
        (∀ r : A, algebraMap O k (r:O) = algebraMap l k (algebraMap A l r)) →
        ∀ (B : S) (E D : R) (p : M →ₐ[F] M) (h : ℕ),
        TransportReferenceIntegral A x y (p x) (p y) D.val E.val B.val h →
        ∃ (b : pdInfinityRing X) (e d : X.CoordinateRing),
        IsCoprime (traceFrobZ X) b ∧ IsCoprime (traceFrobY X * e) d ∧
        traceTransportOverlapMap X b =
          (algebraMap X.CoordinateRing (pdAffineIntersection X) e)^3 * traceTransportOverlapMap X (traceFrobZ X)^h ∧
        transportOpenRead (X.map (algebraMap A l)) s t (g B : K) (f E : K) (f D : K)
          ((traceCurveExtension X l).infinity b) ((traceCurveExtension X l).affine e)
          ((traceCurveExtension X l).affine d) ∧
        (∃ (u : X.CoordinateRing →ₐ[A] M) (v : pdInfinityRing X →ₐ[A] M)
          (w : pdAffineIntersection X →ₐ[A] M),
          (∀ a, w (algebraMap X.CoordinateRing (pdAffineIntersection X) a) = u a) ∧
          u (traceFrobX X) = x ∧ u (traceFrobY X) = y ∧
          v (traceFrobT X) = x/y ∧ v (traceFrobZ X) = y⁻¹ ∧
          TransportReferenceIntegral A x y (p x) (p y) (u d) (u e) (v b) h)
variable {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
variable (U : ValuationSubring F) [DecidableEq (ResidueField U)] [Infinite (ResidueField U)]
  [IsAlgClosed (ResidueField U)]
variable (L : WeierstrassCurve F) [L.IsElliptic] [DecidableEq L.toAffine.FunctionField]
variable (D₀ : WeierstrassCurve (ResidueField U)) [D₀.IsElliptic] [DecidableEq D₀.toAffine.FunctionField]
local notation "M₀" => L.toAffine.FunctionField
local notation "K₀" => D₀.toAffine.FunctionField
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem transport_open_vertical_y_ne (atlas : TraceAtlas L.toAffine) (c : F) :
    traceGenericY L.toAffine - algebraMap F M₀ c ≠ 0 := by
  apply sub_ne_zero.mpr
  exact trace_ne_constant_of_order_ne_zero (atlas.F 0) (x:=traceGenericY L.toAffine)
    (by rw [atlas.oy]; norm_num) c
theorem transport_open_vertical_actual (atlas : TraceAtlas L.toAffine) (atlas' : TraceAtlas D₀.toAffine)
    (W₀ : WeierstrassCurve U) (ge : W₀.map (algebraMap U F) = L)
    (gd : W₀.map (residue U) = D₀) (c : U) (q : ResidueField U) (eq : residue U c = q) :
    letI : Algebra U M₀ := ((algebraMap F M₀).comp (algebraMap U F)).toAlgebra
    let W := (transportVertical c • W₀).toAffine
    let x := traceGenericX L.toAffine
    let y := traceGenericY L.toAffine - algebraMap F M₀ (algebraMap U F c)
    let s := traceGenericX D₀.toAffine
    let t := traceGenericY D₀.toAffine - algebraMap (ResidueField U) K₀ q
    let R := Algebra.adjoin U ({x,y} : Set M₀)
    let S := Algebra.adjoin U ({x/y,y⁻¹} : Set M₀)
    ∃ (f : R →+* Algebra.adjoin (ResidueField U) ({s,t} : Set K₀))
      (g : S →+* Algebra.adjoin (ResidueField U) ({s/t,t⁻¹} : Set K₀)),
      Function.Surjective f ∧ Function.Surjective g ∧ RingHom.ker f ≤ (maximalIdeal U).map (algebraMap U R) ∧
      RingHom.ker g ≤ (maximalIdeal U).map (algebraMap U S) ∧
      (∀ a : U, (f (algebraMap U R a) : K₀) = algebraMap (ResidueField U) K₀ (algebraMap U (ResidueField U) a)) ∧
      (∀ (a : R), (a:M₀) = x → (f a : K₀) = s) ∧
      (∀ (a : R), (a:M₀) = y → (f a : K₀) = t) ∧
      (∀ (b : S), (b:M₀) = y⁻¹ → (g b : K₀) = t⁻¹) ∧
      (∀ (n : ℕ) (a : R) (b : S), (a:M₀) = y^n*(b:M₀) → (f a : K₀) = t^n*(g b : K₀)) ∧
      TransportOpenVerticalSmall (F:=F) (k:=ResidueField U) W x y s t f g := by
  letI : Algebra U M₀ := ((algebraMap F M₀).comp (algebraMap U F)).toAlgebra
  intro W x y s t
  have ny := transport_open_vertical_y_ne L atlas (algebraMap U F c)
  have nt := transport_open_vertical_y_ne D₀ atlas' q
  have ew : W.map (algebraMap U F) = (transportVertical (algebraMap U F c) • L).toAffine := by
    change WeierstrassCurve.map (transportVertical c • W₀) (algebraMap U F) = transportVertical (algebraMap U F c) • L
    rw [transport_vertical_curve,ge]
  have ed : W.map (algebraMap U (ResidueField U)) = (transportVertical q • D₀).toAffine := by
    change WeierstrassCurve.map (transportVertical c • W₀) (residue U) = transportVertical q • D₀
    rw [transport_vertical_curve,gd,eq]
  obtain ⟨i,j,l,hi,hj,hl,la,lb,ix,iy,jt,jz,ri,rj⟩ :=
    transport_open_vertical_range L atlas (algebraMap U F c) (O:=↥U) Subtype.val_injective
      (fun _ => rfl) W ew ny
  obtain ⟨p,hp,px,py⟩ := transport_open_vertical_affine D₀ atlas' q _ ed
  have rp : p.range = Algebra.adjoin (ResidueField U) ({s,t} : Set K₀) := by
    change p.range = Algebra.adjoin (ResidueField U)
      ({traceGenericX D₀.toAffine,traceGenericY D₀.toAffine - algebraMap (ResidueField U) K₀ q} : Set K₀)
    rw [← px,← py]
    exact transport_integral_chart_range (W.map (algebraMap U (ResidueField U))).polynomial p
  obtain ⟨i',j',l',hi',hj',hl',la',lb',ix',iy',jt',jz',ri',rj'⟩ :=
    transport_integral_full_range_aux (W.map (algebraMap U (ResidueField U))) s t p hp px py rp nt
  have ker : RingHom.ker (algebraMap U (ResidueField U)) ≤ maximalIdeal U := by
    intro r hr
    exact (residue_eq_zero_iff r).mp (RingHom.mem_ker.mp hr)
  obtain ⟨f,g,sf,sg,kf,kg,fc,fx,fy,gz,compat,small⟩ := transport_open_vertical_arm (F:=F) (M:=M₀) (K:=K₀) (k:=ResidueField U) (O:=↥U) W residue_surjective (maximalIdeal U) ker x y s t ny nt
    i j l hi hj hl la lb ix iy jt jz ri rj i' j' l' hi' hj' hl' la' lb' ix' iy' jt' jz' ri' rj'
  exact ⟨f,g,sf,sg,kf,kg,fc,fx,fy,gz,compat,small⟩
#print axioms transport_open_vertical_actual
end Q484.Crystal
