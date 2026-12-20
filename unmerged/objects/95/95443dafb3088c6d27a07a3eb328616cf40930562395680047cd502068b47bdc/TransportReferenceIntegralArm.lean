import Q484.CrystalFull.TransportOpenFiniteArm
import Q484.CrystalFull.TransportReferenceIntegralPair
import Q484.CrystalFull.TransportIntegralOpensPair
import Q484.CrystalFull.TransportIntegralInjectRange
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency true
variable {O M F : Type u} [CommRing O] [Field M] [Field F] [Algebra O M] [Algebra O F] [Algebra F K]

theorem transport_reference_integral_arm (A : Subring O) [Algebra A k]
    (W : WeierstrassCurve.Affine A)
    (u : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
    (U : WeierstrassCurve.Affine O)
    (m : U.CoordinateRing →ₐ[O] M) (n : pdInfinityRing U →ₐ[O] M)
    (p : (U.map (algebraMap O F)).CoordinateRing →ₐ[F] K)
    (q : pdInfinityRing (U.map (algebraMap O F)) →ₐ[F] K)
    (x y : M) (s t : K)
    (ux : u (traceFrobX W) = x) (uy : u (traceFrobY W) = y)
    (vt : v (traceFrobT W) = x/y) (vz : v (traceFrobZ W) = y⁻¹)
    (mx : m (traceFrobX U) = x) (my : m (traceFrobY U) = y)
    (nt : n (traceFrobT U) = x/y) (nz : n (traceFrobZ U) = y⁻¹)
    (px : p (traceFrobX (U.map (algebraMap O F))) = s)
    (py : p (traceFrobY (U.map (algebraMap O F))) = t)
    (qt : q (traceFrobT (U.map (algebraMap O F))) = s/t)
    (qz : q (traceFrobZ (U.map (algebraMap O F))) = t⁻¹)
    (hc : ∀ r : A, algebraMap F K (algebraMap O F (r:O)) = algebraMap k K (algebraMap A k r))
    (V : WeierstrassCurve.Affine k) (eq : W.map (algebraMap A k) = V)
    (i : V.CoordinateRing →ₐ[k] K) (j : pdInfinityRing V →ₐ[k] K)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ix : i (traceFrobX V) = s) (iy : i (traceFrobY V) = t)
    (jt : j (traceFrobT V) = s/t) (jz : j (traceFrobZ V) = t⁻¹) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ (f : R →+* Algebra.adjoin F ({s,t} : Set K))
      (g : S →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a : R) c, (a:M) = m c → (f a : K) = p ((traceCurveExtension U F).affine c)) →
      (∀ (b : S) c, (b:M) = n c → (g b : K) = q ((traceCurveExtension U F).infinity c)) →
      ∀ (B : S) (E D : R) (P Q : M) (h : ℕ),
      TransportReferenceIntegral A x y P Q D.val E.val B.val h →
      Function.Injective u → Function.Injective v →
      ∀ (w : pdAffineIntersection W →ₐ[A] M), Function.Injective w →
      (∀ a, w (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = u a) →
      (∀ a, w (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = v a) →
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing),
      v b = B.val ∧ u e = E.val ∧ u d = D.val ∧
      IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
      traceTransportOverlapMap W b =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^h ∧
      transportOpenRead (W.map (algebraMap A k)) s t (g B : K) (f E : K) (f D : K)
        ((traceCurveExtension W k).infinity b) ((traceCurveExtension W k).affine e)
        ((traceCurveExtension W k).affine d) := by
  intro R S f g ef eg B E D P Q h a hu hv w hw ia ib
  obtain ⟨d₀,e₀,b₀,hd,he,hb,cb,ce,be,_⟩ := a.2.2
  let R₀ := Algebra.adjoin A ({x,y} : Set M)
  let S₀ := Algebra.adjoin A ({x/y,y⁻¹} : Set M)
  let Y : R₀ := ⟨y,Algebra.subset_adjoin (by simp)⟩
  let Z : S₀ := ⟨y⁻¹,Algebra.subset_adjoin (by simp)⟩
  have ru : u.range = R₀ := by
    unfold R₀
    rw [← ux,← uy]
    exact transport_integral_chart_range W.polynomial u
  have rv : v.range = S₀ := by
    unfold S₀
    rw [← vt,← vz]
    exact transport_integral_chart_range (pdInfinityPolynomial W) v
  obtain ⟨b,e,d,hb',he',hd',c₁,c₂,ov⟩ := transport_integral_opens_pair W u v w hu hv hw ia ib
    R₀ S₀ ru rv Y e₀ d₀ Z b₀ h uy vz ce cb be
  refine ⟨b,e,d,hb'.trans hb,he'.trans he,hd'.trans hd,c₁,c₂,ov,?_⟩
  exact transport_open_read_arm A W u v U m n p q x y s t ux uy vt vz mx my nt nz px py qt qz hc
    V eq i j hi hj ix iy jt jz f g ef eg b e d B E D (hb'.trans hb) (he'.trans he) (hd'.trans hd)
#print axioms transport_reference_integral_arm
end Q484.Crystal
