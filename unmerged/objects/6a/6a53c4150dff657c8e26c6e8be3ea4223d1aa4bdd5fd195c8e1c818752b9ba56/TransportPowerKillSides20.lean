import Q484.CrystalFull.TransportPowerKillCover
namespace Q484.Crystal
universe u
def sideAtlas20 {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    [CommRing U] [CommRing V] [CommRing S]
    [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
    {L M J : Type*} {D₀ : Ideal R} (P : PrimitiveCover R B C T U V S L M J)
    (g : DividedPowers D₀) (N : ℕ) : Prop :=
    ∃ (I : Ideal U) (J' : Ideal V) (h : DividedPowers I) (k : DividedPowers J')
      (pos : 0 < N) (hu : (N : U) = 0) (hv : (N : V) = 0),
      I = D₀.map (algebraMap R U) ∧ J' = D₀.map (algebraMap R V) ∧
      g.IsDPMorphism h (algebraMap R U) ∧ g.IsDPMorphism k (algebraMap R V) ∧
      Nonempty (TraceChartSystem P.left I h pos hu) ∧ Nonempty (TraceChartSystem P.right J' k pos hv)
end Q484.Crystal
namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R U V S T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [CommRing T] [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Module Uᵐᵒᵖ (KaehlerDifferential R U)] [IsCentralScalar U (KaehlerDifferential R U)] [IsScalarTower R Uᵐᵒᵖ (KaehlerDifferential R U)]
  [Module Vᵐᵒᵖ (KaehlerDifferential R V)] [IsCentralScalar V (KaehlerDifferential R V)] [IsScalarTower R Vᵐᵒᵖ (KaehlerDifferential R V)]
  {L M : Type*} {N : ℕ} {I : Ideal U} {J : Ideal V} {K : Ideal S} {D₀ : Ideal R}

set_option maxHeartbeats 5000000 in
theorem grid20_plane_cover (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    (g : DividedPowers D₀) (h : DividedPowers I) (k : DividedPowers J) (d : DividedPowers K)
    (pos : 0 < N) (hu : (N : U) = 0) (hv : (N : V) = 0) (hs : (N : S) = 0)
    (iu : I = D₀.map (algebraMap R U)) (iv : J = D₀.map (algebraMap R V))
    (pu : g.IsDPMorphism h (algebraMap R U)) (pv : g.IsDPMorphism k (algebraMap R V))
    (lu : h.IsDPMorphism d (algebraMap U S)) (lv : k.IsDPMorphism d (algebraMap V S))
    (x y a b : L → U) (t z c e : M → V)
    (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (ht : ∀ i j, t i-t j ∈ J) (hz : ∀ i j, z i-z j ∈ J)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (au : ∀ i, let A := W.map (algebraMap R U)
      a i*(A.a₁*y i-(3*(x i)^2+2*A.a₂*x i+A.a₄))+b i*(2*y i+A.a₁*x i+A.a₃) = 1)
    (av : ∀ i, c i*pdInfinityFx W (t i) (z i)+e i*pdInfinityFz W (t i) (z i) = 1)
    (ks : K = D₀.map (algebraMap R S)) (ps : g.IsDPMorphism d (algebraMap R S))
    {F : PrimitiveSystem R T S (L ⊕ M)} (Q : TraceChartSystem F K d pos hs)
    (u v w : L ⊕ M → S) (inv : ∀ j, v j*w j = 1)
    (left : ∀ i, u (.inl i) = algebraMap U S (x i) ∧ v (.inl i) = algebraMap U S (y i))
    (right : ∀ i, u (.inr i)*w (.inr i) = algebraMap V S (t i) ∧ w (.inr i) = algebraMap V S (z i)) :
    let xx := AdjoinRoot.of W.polynomial X
    let yy := AdjoinRoot.root W.polynomial
    let tt := AdjoinRoot.of (pdInfinityPolynomial W) X
    let zz := AdjoinRoot.root (pdInfinityPolynomial W)
    let X₀ := algebraMap W.CoordinateRing T xx
    let Y₀ := algebraMap W.CoordinateRing T yy
    algebraMap (pdInfinityRing W) T tt = X₀ * algebraMap (pdInfinityRing W) T zz →
    Y₀ * algebraMap (pdInfinityRing W) T zz = 1 →
    (∀ j, Q.atlas.f j X₀ = u j ∧ Q.atlas.f j Y₀ = v j) →
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) T U V S L M (L ⊕ M),
      (∀ i, P.left.f i xx = x i ∧ P.left.f i yy = y i) ∧
      (∀ i, P.right.f i tt = t i ∧ P.right.f i zz = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      sideAtlas20 P g N ∧ P.realized g N := by
  intro xx yy tt zz X₀ Y₀ ct cz vals
  obtain ⟨E,P,ep,cp⟩ := trace_transport_chart_u W g h iu pu pos hu x y a b hx hy bu au
  obtain ⟨G,A,ea,ca⟩ := trace_transport_chart_v W k pos hv g iv pv t z c e ht hz bv av
  obtain ⟨hl⟩ := trace_chart_square_u W P Q Sum.inl lu a b
    (fun i => by simp only [(ep i).1,(ep i).2]; exact au i)
    (fun i => by rw [(ep i).1,(ep i).2]; exact cp i)
    (fun i => by rw [(ep i).1,(ep i).2]; exact ⟨(vals _).1.trans (left i).1,(vals _).2.trans (left i).2⟩)
  have pts := trace_transport_open_points A.atlas Q.atlas Sum.inr tt zz X₀ Y₀ ct cz u v w vals inv
    (fun i => by dsimp only [tt,zz]; rw [(ea i).1,(ea i).2]; exact right i)
  obtain ⟨hr⟩ := trace_infinity_square W A Q Sum.inr lv c e
    (fun i => by rw [(ea i).1,(ea i).2]; exact av i)
    (fun i => by rw [(ea i).1,(ea i).2]; exact ca i) pts
  let H := PrimitiveCover.ofTraceCharts hl hr
  refine ⟨H,?_,?_,(fun i j r s => H.homology_independent r s i j),⟨I,J,h,k,pos,hu,hv,iu,iv,pu,pv,⟨P⟩,⟨A⟩⟩,?_⟩
  · change ∀ i, E.f i xx = x i ∧ E.f i yy = y i
    rw [P.ef]
    exact ep
  · change ∀ i, G.f i tt = t i ∧ G.f i zz = z i
    rw [A.ef]
    exact ea

  · refine ⟨?_,?_,K,d,pos,hs,ks,ps,⟨Q⟩⟩
    · intro i x y
      change E.pull i (x • D R W.CoordinateRing y) = E.f i x • D R U (E.f i y)
      rw [P.ef]
      exact P.pair i x y
    · intro i x y
      change G.pull i (x • D R (pdInfinityRing W) y) = G.f i x • D R V (G.f i y)
      rw [A.ef]
      exact A.pair i x y

end Q484.Crystal

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R U V S T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [CommRing T] [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Module Uᵐᵒᵖ (KaehlerDifferential R U)] [IsCentralScalar U (KaehlerDifferential R U)] [IsScalarTower R Uᵐᵒᵖ (KaehlerDifferential R U)]
  [Module Vᵐᵒᵖ (KaehlerDifferential R V)] [IsCentralScalar V (KaehlerDifferential R V)] [IsScalarTower R Vᵐᵒᵖ (KaehlerDifferential R V)]
  {L M : Type*} {N : ℕ} {I : Ideal U} {J : Ideal V} {K : Ideal S} {D₀ : Ideal R}

set_option maxHeartbeats 5000000 in
theorem grid20_plane_overlap (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    [Module Sᵐᵒᵖ (KaehlerDifferential R S)] [IsCentralScalar S (KaehlerDifferential R S)] [IsScalarTower R Sᵐᵒᵖ (KaehlerDifferential R S)]
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    (g : DividedPowers D₀) (h : DividedPowers I) (k : DividedPowers J) (d : DividedPowers K)
    (pos : 0 < N) (hu : (N : U) = 0) (hv : (N : V) = 0) (hs : (N : S) = 0)
    (iu : I = D₀.map (algebraMap R U)) (iv : J = D₀.map (algebraMap R V))
    (pu : g.IsDPMorphism h (algebraMap R U)) (pv : g.IsDPMorphism k (algebraMap R V))
    (lu : h.IsDPMorphism d (algebraMap U S)) (lv : k.IsDPMorphism d (algebraMap V S))
    (x y a b : L → U) (t z c e : M → V)
    (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (ht : ∀ i j, t i-t j ∈ J) (hz : ∀ i j, z i-z j ∈ J)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (au : ∀ i, let A := W.map (algebraMap R U)
      a i*(A.a₁*y i-(3*(x i)^2+2*A.a₂*x i+A.a₄))+b i*(2*y i+A.a₁*x i+A.a₃) = 1)
    (av : ∀ i, c i*pdInfinityFx W (t i) (z i)+e i*pdInfinityFz W (t i) (z i) = 1)
    (ks : K = D₀.map (algebraMap R S)) (ps : g.IsDPMorphism d (algebraMap R S))
    (nil : ∀ r ∈ K, IsNilpotent r) (q : ℕ) (x₀ y₀ z₀ : S) (unit : y₀*z₀ = 1)
    (left : ∀ i, Ideal.Quotient.mk K (algebraMap U S (x i)) = Ideal.Quotient.mk K (x₀^q) ∧
      Ideal.Quotient.mk K (algebraMap U S (y i)) = Ideal.Quotient.mk K (y₀^q))
    (right : ∀ i, Ideal.Quotient.mk K (algebraMap V S (t i)) = Ideal.Quotient.mk K ((x₀*z₀)^q) ∧
      Ideal.Quotient.mk K (algebraMap V S (z i)) = Ideal.Quotient.mk K (z₀^q)) :
    let xx := AdjoinRoot.of W.polynomial X
    let yy := AdjoinRoot.root W.polynomial
    let tt := AdjoinRoot.of (pdInfinityPolynomial W) X
    let zz := AdjoinRoot.root (pdInfinityPolynomial W)
    let X₀ := algebraMap W.CoordinateRing T xx
    let Y₀ := algebraMap W.CoordinateRing T yy
    algebraMap (pdInfinityRing W) T tt = X₀ * algebraMap (pdInfinityRing W) T zz →
    Y₀ * algebraMap (pdInfinityRing W) T zz = 1 →
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) T U V S L M (L ⊕ M),
      (∀ i, P.left.f i xx = x i ∧ P.left.f i yy = y i) ∧
      (∀ i, P.right.f i tt = t i ∧ P.right.f i zz = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      sideAtlas20 P g N ∧ P.realized g N := by
  intro xx yy tt zz X₀ Y₀ ct cz
  have eqv (i : M) : pdInfinityEq (W.map (algebraMap R S))
      (algebraMap V S (t i)) (algebraMap V S (z i)) = 0 := by
    simpa only [pdInfinityEq, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply, map_add, map_sub,
      map_mul, map_pow, map_zero, ← IsScalarTower.algebraMap_apply R V S]
      using congrArg (algebraMap V S) (bv i)
  obtain ⟨u,v,w,base,inv,dx,dy,le,ri⟩ := trace_transport_overlap_points K nil
    (W.map (algebraMap R S)) q x₀ y₀ z₀ unit
    (fun i => algebraMap U S (x i)) (fun i => algebraMap U S (y i))
    (fun i => algebraMap V S (t i)) (fun i => algebraMap V S (z i))
    (fun i => ⟨trace_transport_u_map W (IsScalarTower.toAlgHom R U S) _ _ (bu i),left i⟩)
    (fun i => ⟨eqv i,right i⟩)
  choose A B bez using fun i => smooth_partials_coprime (W.map (algebraMap R S)) (base i)
  obtain ⟨F,Q,vals⟩ := trace_transport_primitive_u_local W T g d ks ps pos hs
    u v A B (fun i j => dx j i) (fun i j => dy j i) base bez
    (fun i => ⟨⟨v i, w i, inv i, (mul_comm _ _).trans (inv i)⟩, rfl⟩)
  exact grid20_plane_cover (T := T) W g h k d pos hu hv hs iu iv pu pv lu lv
    x y a b t z c e hx hy ht hz bu bv au av ks ps Q u v w inv le ri ct cz vals

end Q484.Crystal



namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R U V S T : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing S]
  [CommRing T] [Algebra R U] [Algebra R V] [Algebra R S] [Algebra R T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Module Uᵐᵒᵖ (KaehlerDifferential R U)] [IsCentralScalar U (KaehlerDifferential R U)] [IsScalarTower R Uᵐᵒᵖ (KaehlerDifferential R U)]
  [Module Vᵐᵒᵖ (KaehlerDifferential R V)] [IsCentralScalar V (KaehlerDifferential R V)] [IsScalarTower R Vᵐᵒᵖ (KaehlerDifferential R V)]
  {L M : Type*} {N : ℕ} {I : Ideal U} {J : Ideal V} {K : Ideal S} {D₀ : Ideal R}

set_option maxHeartbeats 5000000 in
theorem grid20_plane_level (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) T]
    [Module Sᵐᵒᵖ (KaehlerDifferential R S)] [IsCentralScalar S (KaehlerDifferential R S)] [IsScalarTower R Sᵐᵒᵖ (KaehlerDifferential R S)]
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x₀ y₀ : U) (t₀ z₀ : V)
    (compat : algebraMap V S t₀ = algebraMap U S x₀ * algebraMap V S z₀)
    (unit : algebraMap U S y₀ * algebraMap V S z₀ = 1)
    (x y : L → U) (t z : M → V)
    (bu : ∀ i, (W.map (algebraMap R U)).Equation (x i) (y i))
    (bv : ∀ i, pdInfinityEq W (t i) (z i) = 0)
    (left : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R U))
                 r (x i) = r (x₀^q) ∧ r (y i) = r (y₀^q))
    (right : ∀ i, let r := Ideal.Quotient.mk (D₀.map (algebraMap R V))
                  r (t i) = r (t₀^q) ∧ r (z i) = r (z₀^q)) :
    let xx := AdjoinRoot.of W.polynomial X
    let yy := AdjoinRoot.root W.polynomial
    let tt := AdjoinRoot.of (pdInfinityPolynomial W) X
    let zz := AdjoinRoot.root (pdInfinityPolynomial W)
    let X₀ := algebraMap W.CoordinateRing T xx
    let Y₀ := algebraMap W.CoordinateRing T yy
    algebraMap (pdInfinityRing W) T tt = X₀ * algebraMap (pdInfinityRing W) T zz →
    Y₀ * algebraMap (pdInfinityRing W) T zz = 1 →
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) T U V S L M (L ⊕ M),
      (∀ i, P.left.f i xx = x i ∧ P.left.f i yy = y i) ∧
      (∀ i, P.right.f i tt = t i ∧ P.right.f i zz = z i) ∧
      (∀ i j r s, P.homologyMap i j = P.homologyMap r s) ∧
      sideAtlas20 P g (p^n) ∧ P.realized g (p^n) := by
  intro xx yy tt zz X₀ Y₀ ct cz
  obtain ⟨h,k,d,pu,pv,ps,lu,lv⟩ := trace_transport_pd_three g m hm U V S
  obtain ⟨hu,_⟩ := trace_transport_pd_level U hp hn h
  obtain ⟨hv,_⟩ := trace_transport_pd_level V hp hn k
  obtain ⟨hs,nil⟩ := trace_transport_pd_level S hp hn d
  have mapU : (D₀.map (algebraMap R U)).map (algebraMap U S) ≤ D₀.map (algebraMap R S) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R U S]
  have mapV : (D₀.map (algebraMap R V)).map (algebraMap V S) ≤ D₀.map (algebraMap R S) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R V S]
  obtain ⟨le,ri⟩ := trace_transport_overlap_residue mapU mapV q x₀ y₀ t₀ z₀ compat x y t z left right
  choose a b au using fun i => smooth_partials_coprime (W.map (algebraMap R U)) (bu i)
  have inf (i : M) : pdInfinityEq (W.map (algebraMap R V)) (t i) (z i) = 0 := by
    simpa only [pdInfinityEq, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply] using bv i
  choose c e av using fun i => trace_transport_inf_smooth (W.map (algebraMap R V)) _ _ (inf i)
  refine grid20_plane_overlap (T := T) W g h k d (pow_pos hp.pos n) hu hv hs
    rfl rfl pu pv lu lv x y a b t z c e ?_ ?_ ?_ ?_ bu bv au ?_ rfl ps nil q _ _ _ unit le ri ct cz
  · exact fun i j => Ideal.Quotient.eq.mp ((left i).1.trans (left j).1.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((left i).2.trans (left j).2.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((right i).1.trans (right j).1.symm)
  · exact fun i j => Ideal.Quotient.eq.mp ((right i).2.trans (right j).2.symm)
  · intro i
    simpa only [pdInfinityFx,pdInfinityFz, WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆, Algebra.algebraMap_self_apply] using av i

end Q484.Crystal

namespace Q484.Crystal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R}
private def pk20UnopRing (B : Type u) [CommRing B] : Bᵐᵒᵖ →+* B where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)

local instance pk20RightModule (B : Type u) [CommRing B] [Algebra R B] :
    Module Bᵐᵒᵖ (KaehlerDifferential R B) :=
  Module.compHom _ (pk20UnopRing B)

local instance pk20Central (B : Type u) [CommRing B] [Algebra R B] :
    IsCentralScalar B (KaehlerDifferential R B) := ⟨fun _ _ => rfl⟩

local instance pk20Tower (B : Type u) [CommRing B] [Algebra R B] :
    IsScalarTower R Bᵐᵒᵖ (KaehlerDifferential R B) where
  smul_assoc r b x := by
    change (r • MulOpposite.unop b) • x = r • (MulOpposite.unop b • x)
    exact smul_assoc _ _ _


variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]

set_option maxHeartbeats 6000000 in
theorem transportPowerKillSides20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x y : X) (t z : Y)
    (compat : algebraMap Y Z t = algebraMap X Z x * algebraMap Y Z z)
    (unit : algebraMap X Z y * algebraMap Y Z z = 1)
    (a b : W.CoordinateRing →ₐ[R] X) (c d : pdInfinityRing W →ₐ[R] Y)
    (ha : let π := Ideal.Quotient.mk (D₀.map (algebraMap R X))
      π (a (traceFrobX W)) = π (x^q) ∧ π (a (traceFrobY W)) = π (y^q))
    (hb : let π := Ideal.Quotient.mk (D₀.map (algebraMap R X))
      π (b (traceFrobX W)) = π (x^q) ∧ π (b (traceFrobY W)) = π (y^q))
    (hc : let π := Ideal.Quotient.mk (D₀.map (algebraMap R Y))
      π (c (traceFrobT W)) = π (t^q) ∧ π (c (traceFrobZ W)) = π (z^q))
    (hd : let π := Ideal.Quotient.mk (D₀.map (algebraMap R Y))
      π (d (traceFrobT W)) = π (t^q) ∧ π (d (traceFrobZ W)) = π (z^q)) :
    ∃ H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        X Y Z (ULift.{u} Bool) (ULift.{u} Bool) ((ULift.{u} Bool) ⊕ (ULift.{u} Bool)),
      sideAtlas20 H g (p^n) ∧ H.realized g (p^n) ∧ H.left.f ⟨false⟩ = a ∧ H.left.f ⟨true⟩ = b ∧
      H.right.f ⟨false⟩ = c ∧ H.right.f ⟨true⟩ = d := by
  let f : (ULift.{u} Bool) → W.CoordinateRing →ₐ[R] X := fun i => if i.down then b else a
  let h : (ULift.{u} Bool) → pdInfinityRing W →ₐ[R] Y := fun i => if i.down then d else c
  have u (i : (ULift.{u} Bool)) :
      (W.map (algebraMap R X)).Equation (f i (traceFrobX W)) (f i (traceFrobY W)) := by
    have eq := trace_transport_frob_basis_affine W
    rw [WeierstrassCurve.Affine.equation_iff] at eq ⊢
    simpa only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes] using congrArg (f i) eq
  have v (i : (ULift.{u} Bool)) : pdInfinityEq W (h i (traceFrobT W)) (h i (traceFrobZ W)) = 0 := by
    simpa only [pdInfinityEq, Algebra.algebraMap_self_apply, WeierstrassCurve.Affine.map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_sub, map_pow,
      map_zero, AlgHom.commutes] using congrArg (h i) (trace_transport_frob_basis_infinity W)
  letI := trace_transport_overlap_localization W
  obtain ⟨H,hl,hr,_,sides,real⟩ :=
    grid20_plane_level (S := Z) (T := pdAffineIntersection W) W g m hm hp hn q x y t z compat unit
      (fun i => f i (traceFrobX W)) (fun i => f i (traceFrobY W))
      (fun i => h i (traceFrobT W)) (fun i => h i (traceFrobZ W)) u v
      (fun i => by rcases i with ⟨_|_⟩; exact ha; exact hb) (fun i => by rcases i with ⟨_|_⟩; exact hc; exact hd)
      (trace_transport_overlap_coordinates W).1 (trace_transport_overlap_coordinates W).2
  exact ⟨H,sides,real,trace_transport_u_ext W _ _ (hl ⟨false⟩).1 (hl ⟨false⟩).2,
    trace_transport_u_ext W _ _ (hl ⟨true⟩).1 (hl ⟨true⟩).2,
    trace_infinity_ext W _ _ (hr ⟨false⟩).1 (hr ⟨false⟩).2,
    trace_infinity_ext W _ _ (hr ⟨true⟩).1 (hr ⟨true⟩).2⟩

#print axioms transportPowerKillSides20
end
end Q484.Crystal

