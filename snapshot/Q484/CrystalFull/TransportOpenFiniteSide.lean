import Q484.CrystalFull.TransportReferenceIntegralArm
import Q484.CrystalFull.TransportOpenFiniteBase
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency true
variable {O M F : Type u} [CommRing O] [IsDomain O] [Field M] [Field F] [Algebra O M] [Algebra O F] [Algebra F K]

theorem transport_reference_open_side (A : Subring O) [Algebra A k] [Algebra k F] [IsScalarTower k F K]
    (W : WeierstrassCurve.Affine A)
    (U : WeierstrassCurve.Affine O)
    (m : U.CoordinateRing →ₐ[O] M) (n : pdInfinityRing U →ₐ[O] M)
    (p : (U.map (algebraMap O F)).CoordinateRing →ₐ[F] K)
    (q : pdInfinityRing (U.map (algebraMap O F)) →ₐ[F] K)
    (x y : M) (s t : K)
    (hm : Function.Injective m) (hp : Function.Injective p)
    (hy : y ≠ 0) (ht : t ≠ 0)
    (mx : m (traceFrobX U) = x) (my : m (traceFrobY U) = y)
    (nt : n (traceFrobT U) = x/y) (nz : n (traceFrobZ U) = y⁻¹)
    (px : p (traceFrobX (U.map (algebraMap O F))) = s)
    (py : p (traceFrobY (U.map (algebraMap O F))) = t)
    (qt : q (traceFrobT (U.map (algebraMap O F))) = s/t)
    (qz : q (traceFrobZ (U.map (algebraMap O F))) = t⁻¹)
    (hw : W.map (algebraMap A O) = U)
    (hc : ∀ r : A, algebraMap O F (r:O) = algebraMap k F (algebraMap A k r)) :
    let R := Algebra.adjoin O ({x,y} : Set M)
    let S := Algebra.adjoin O ({x/y,y⁻¹} : Set M)
    ∀ (f : R →+* Algebra.adjoin F ({s,t} : Set K))
      (g : S →+* Algebra.adjoin F ({s/t,t⁻¹} : Set K)),
      (∀ (a : R) c, (a:M) = m c → (f a : K) = p ((traceCurveExtension U F).affine c)) →
      (∀ (b : S) c, (b:M) = n c → (g b : K) = q ((traceCurveExtension U F).infinity c)) →
      ∀ (B : S) (E D : R) (P Q : M) (h : ℕ),
      TransportReferenceIntegral A x y P Q D.val E.val B.val h →
      ∃ (u : W.CoordinateRing →ₐ[A] M) (v : pdInfinityRing W →ₐ[A] M)
        (w : pdAffineIntersection W →ₐ[A] M),
      Function.Injective u ∧ Function.Injective v ∧ Function.Injective w ∧
      (∀ a, w (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = u a) ∧
      (∀ a, w (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = v a) ∧
      u (traceFrobX W) = x ∧ u (traceFrobY W) = y ∧
      v (traceFrobT W) = x/y ∧ v (traceFrobZ W) = y⁻¹ ∧
      ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing),
      v b = B.val ∧ u e = E.val ∧ u d = D.val ∧
      IsCoprime (traceFrobZ W) b ∧ IsCoprime (traceFrobY W * e) d ∧
      traceTransportOverlapMap W b =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^h ∧
      transportOpenRead (W.map (algebraMap A k)) s t (g B : K) (f E : K) (f D : K)
        ((traceCurveExtension W k).infinity b) ((traceCurveExtension W k).affine e)
        ((traceCurveExtension W k).affine d) := by
  intro R S f g ef eg B E D P Q h a
  let V := W.map (algebraMap A k)
  have eq : V.map (algebraMap k F) = U.map (algebraMap O F) := by
    rw [← hw]
    change (WeierstrassCurve.map W (algebraMap A k)).map (algebraMap k F) =
      (WeierstrassCurve.map W (algebraMap A O)).map (algebraMap O F)
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext fun r => (hc r).symm
  obtain ⟨u,v,w,hu,hv,hw',ia,ib,ux,uy,vt,vz⟩ := transport_open_inject_source W U hw
    (show Function.Injective (algebraMap A O) from Subtype.val_injective)
    (fun _ => rfl) m hm x y mx my hy
  obtain ⟨i,j,_,hi,hj,_,_,_,ix,iy,jt,jz⟩ := transport_open_inject_source V _ eq
    (algebraMap k F).injective (fun r => (IsScalarTower.algebraMap_apply k F K r).symm)
    p hp s t px py ht
  have hcc (r : A) : algebraMap F K (algebraMap O F (r:O)) = algebraMap k K (algebraMap A k r) := by
    rw [hc,← IsScalarTower.algebraMap_apply k F K]
  exact ⟨u,v,w,hu,hv,hw',ia,ib,ux,uy,vt,vz,
    transport_reference_integral_arm A W u v U m n p q x y s t ux uy vt vz mx my nt nz px py qt qz
      hcc V rfl i j hi hj ix iy jt jz f g ef eg B E D P Q h a hu hv w hw' ia ib⟩

#print axioms transport_reference_open_side
end Q484.Crystal
