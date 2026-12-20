import Q484.Crystal.ExceptionDeuringCrossPullN7
import Q484.CrystalFull.TransportIntegralOpensPair
import Q484.CrystalFull.TransportIntegralOpensNe
namespace Q484.Crystal.NeroFirstCopy
universe u
variable {R L : Type u} [CommRing R] [Nontrivial R] [Field L] [Algebra R L]
set_option maxHeartbeats 2400000
theorem firstDeuringGenericN7 (W : WeierstrassCurve.Affine R)
    (i : W.CoordinateRing →ₐ[R] L) (g : pdInfinityRing W →ₐ[R] L)
    (f : pdAffineIntersection W →ₐ[R] L)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (ib : ∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x)
    (hi : Function.Injective i) (hg : Function.Injective g)
    (hf : Function.Injective f) (Z : WeierstrassCurve.Affine R)
    (i₂ : Z.CoordinateRing →ₐ[R] L) (g₂ : pdInfinityRing Z →ₐ[R] L)
    (f₂ : pdAffineIntersection Z →ₐ[R] L)
    (ia₂ : ∀ x, f₂ (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = i₂ x)
    (ib₂ : ∀ x, f₂ (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) x) = g₂ x)
    (A S : Subalgebra R L) (ri : i.range = A) (rg : g.range = S)
    (y e d : A) (z b : S) (n : ℕ)
    (ha : i (traceFrobY W) = y.val) (hz : g (traceFrobZ W) = z.val)
    (hc : IsCoprime (y*e) d) (hp : IsCoprime z b)
    (eq : b.val = e.val^3 * z.val^n) (hd : d.val ≠ 0)
    (xx : d.val * i₂ (traceFrobX Z) ∈ A)
    (yy : d.val * i₂ (traceFrobY Z) ∈ A)
    (tt : b.val * g₂ (traceFrobT Z) ∈ S)
    (zz : b.val * g₂ (traceFrobZ Z) ∈ S) :
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b.val ∧ i E = e.val ∧ i D = d.val ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
      ∀ {U V J H : Type u} [CommRing U] [CommRing V] [CommRing J] [CommRing H]
        [Algebra R U] [Algebra R V] [Algebra R J] [Algebra R H]
  [Algebra U H] [Algebra V H] [Algebra J H] [Algebra V J]
  [IsScalarTower R U H] [IsScalarTower R V H] [IsScalarTower R J H]
  [IsScalarTower V J H]
    [Algebra W.CoordinateRing J] [Algebra W.CoordinateRing H]
    [Algebra (pdInfinityRing W) J] [Algebra (pdInfinityRing W) V]
    [Algebra (pdAffineIntersection W) J]
    [IsScalarTower R (pdAffineIntersection W) J]
    [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) V J] [IsScalarTower W.CoordinateRing J H]
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing H]
    [IsScalarTower W.CoordinateRing U H]
    [IsLocalization.Away B V] [IsLocalization.Away D U]
    [IsLocalization.Away (traceFrobY W * E * D) H],
    ∃ (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
      (h : pdAffineIntersection Z →ₐ[R] H),
      (∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y)) ∧
      ∃ (jU : U →ₐ[R] L) (jV : V →ₐ[R] L) (jH : H →ₐ[R] L),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = i₂ x) ∧ (∀ y, jV (b y) = g₂ y) ∧ (∀ z, jH (h z) = f₂ z) := by
  obtain ⟨B,E,D,hB,hE,hD,cp,cd,ov⟩ :=
    transport_integral_opens_pair W i g f hi hg hf ia ib A S ri rg y e d z b n ha hz hc hp eq
  have ne : e.val ≠ 0 := by
    intro h
    apply transport_integral_opens_ne W B cp
    apply hg
    rw [hB,eq,h,map_zero]
    simp
  have hy : i (traceFrobY W) ≠ 0 := by
    have h := congrArg f (pdOverlapIso_coordinates W).2.2.2
    rw [map_mul,pdLocY,ia,map_one] at h
    intro bad
    rw [bad,zero_mul] at h
    exact zero_ne_one h
  have hn : i (traceFrobY W * E * D) ≠ 0 := by
    rw [map_mul,map_mul,hE,hD]
    exact mul_ne_zero (mul_ne_zero hy ne) hd
  refine ⟨B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro U V J H
  intros
  apply firstDeuringCrossPullN7 (U:=U) (V:=V) (J:=J) (H:=H) W i g f ia ib hi hg B
    (traceFrobY W * E) D hn Z i₂ g₂ f₂ ia₂ ib₂
  · rw [hD,ri]; exact xx
  · rw [hD,ri]; exact yy
  · rw [hB,rg]; exact tt
  · rw [hB,rg]; exact zz
#print axioms firstDeuringGenericN7
end Q484.Crystal.NeroFirstCopy

