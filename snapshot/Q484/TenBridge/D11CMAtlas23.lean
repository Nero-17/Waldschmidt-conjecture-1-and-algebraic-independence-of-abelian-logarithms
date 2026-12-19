import Q484.TenBridge.D11CMGlue23
import Q484.TenBridge.D11CMOverlapEval23
namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {R : Type} [CommRing R] [Algebra Ω R]

def d11CMmatch23 : ∀ (a b : Bool), (D11CMRing23 a →ₐ[Ω] R) →
    (D11CMRing23 b →ₐ[Ω] R) → Prop
  | false, false, v, w => v = w
  | true, true, v, w => v = w
  | false, true, v, w => d11CMread23 v 0 * d11CMread23 w 1 = d11CMread23 w 0 ∧
      d11CMread23 v 1 * d11CMread23 w 1 = 1
  | true, false, w, v => d11CMread23 v 0 * d11CMread23 w 1 = d11CMread23 w 0 ∧
      d11CMread23 v 1 * d11CMread23 w 1 = 1

theorem d11CMmatch_pull23 (a b : Bool) (v : D11CMRing23 a →ₐ[Ω] R)
    (w : D11CMRing23 b →ₐ[Ω] R) (h : d11CMmatch23 a b v w) :
    d11CMmatch23 a b (v.comp (d11CMpull23 a)) (w.comp (d11CMpull23 b)) := by
  cases a <;> cases b <;> simp only [d11CMmatch23] at h ⊢
  · rw [h]
  · exact d11CMoverlapEval23 v w h.1 h.2
  · exact d11CMoverlapEval23 w v h.1 h.2
  · rw [h]

variable {T : Over (Spec (.of Ω))} (V : T.left.OpenCover.{0})
    (y : V.I₀ → Bool)
    (e : ∀ i : V.I₀, Over.mk (V.f i ≫ T.hom) ≅ Over.mk (chartBase Ω (D11CMRing23 (y i))))

def d11CMinclusion23 (i : V.I₀) : Spec (.of (D11CMRing23 (y i))) ⟶ T.left :=
  (e i).inv.left ≫ V.f i

/-- An affine description of the original chart intersections. Neither the
transition test nor the two projections contain the desired endomorphism. -/
theorem d11CMatlas23
    (transition : ∀ (i j : V.I₀) (R : Type) [CommRing R] [Algebra Ω R]
      (v : D11CMRing23 (y i) →ₐ[Ω] R) (w : D11CMRing23 (y j) →ₐ[Ω] R),
      d11CMmatch23 (y i) (y j) v w →
        Spec.map (CommRingCat.ofHom v.toRingHom) ≫ d11CMinclusion23 (T := T) V y e i =
        Spec.map (CommRingCat.ofHom w.toRingHom) ≫ d11CMinclusion23 (T := T) V y e j)
    (atlas : ∀ i j : V.I₀, ∃ (R : Type) (instR : CommRing R) (algR : Algebra Ω R)
      (v : D11CMRing23 (y i) →ₐ[Ω] R) (w : D11CMRing23 (y j) →ₐ[Ω] R)
      (q : pullback (V.f i) (V.f j) ⟶ Spec (.of R)),
      d11CMmatch23 (y i) (y j) v w ∧
      pullback.fst (V.f i) (V.f j) ≫ (e i).hom.left = q ≫ Spec.map (CommRingCat.ofHom v.toRingHom) ∧
      pullback.snd (V.f i) (V.f j) ≫ (e j).hom.left = q ≫ Spec.map (CommRingCat.ofHom w.toRingHom)) :
    ∃ g : T ⟶ T, ∀ i : V.I₀,
      (Over.homMk (V.f i) rfl : Over.mk (V.f i ≫ T.hom) ⟶ T) ≫ g =
        d11CMlocal23 (T := T) V y e i := by
  apply d11CMglue23 (T := T) V y e
  intro i j
  obtain ⟨A,instA,algA,v,w,q,h,hv,hw⟩ := atlas i j
  have he := transition i j A (v.comp (d11CMpull23 (y i))) (w.comp (d11CMpull23 (y j)))
    (d11CMmatch_pull23 _ _ v w h)
  change pullback.fst (V.f i) (V.f j) ≫ (e i).hom.left ≫
      Spec.map (CommRingCat.ofHom (d11CMpull23 (y i)).toRingHom) ≫ d11CMinclusion23 (T := T) V y e i =
    pullback.snd (V.f i) (V.f j) ≫ (e j).hom.left ≫
      Spec.map (CommRingCat.ofHom (d11CMpull23 (y j)).toRingHom) ≫ d11CMinclusion23 (T := T) V y e j
  rw [← Category.assoc, hv, ← Category.assoc (pullback.snd _ _), hw,
    Category.assoc, Category.assoc q, ← Category.assoc (Spec.map _),
    ← Spec.map_comp, ← Category.assoc (Spec.map _), ← Spec.map_comp]
  exact congrArg (fun z => q ≫ z) he

#print axioms d11CMatlas23
end
end Q484.TenBridge
