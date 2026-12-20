import Q484.CrystalFull.TransportIntegralMapsOpened
namespace Q484.Crystal
universe u
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G
set_option maxHeartbeats 6500000
theorem transport_integral_maps_chosen (hy : Y₀ ≠ 0) (u₀ : M →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (u₀ X₀) (u₀ Y₀) d₀ e₀ b₀ n)
    (B : pdInfinityRing W) (E D : W.CoordinateRing)
    (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
    (f : pdAffineIntersection W →ₐ[R] M)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (hx : i (traceFrobX W) = X₀) (hy' : i (traceFrobY W) = Y₀)
    (ht : g (traceFrobT W) = X₀/Y₀) (hz : g (traceFrobZ W) = Y₀⁻¹)
    (hB : g B = b₀) (hE : i E = e₀) (hD : i D = d₀) :
    ∃ (V J U H : Type u) (_ : CommRing V) (_ : CommRing J) (_ : CommRing U) (_ : CommRing H)
   (_ : Algebra R V) (_ : Algebra R J) (_ : Algebra R U) (_ : Algebra R H)
   (_ : Algebra W.CoordinateRing J) (_ : Algebra (pdInfinityRing W) J) (_ : Algebra V J)
   (_ : Algebra (pdAffineIntersection W) J) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower R V J) (_ : IsScalarTower R W.CoordinateRing J) (_ : IsScalarTower R (pdInfinityRing W) J) (_ : IsScalarTower R (pdAffineIntersection W) J) (_ : IsScalarTower R (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) J)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J) (_ : IsScalarTower (pdInfinityRing W) V J)
   (_ : Algebra V H) (_ : Algebra W.CoordinateRing H) (_ : Algebra U H) (_ : Algebra J H) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower R V H) (_ : IsScalarTower R W.CoordinateRing H) (_ : IsScalarTower R U H)
   (_ : IsScalarTower R J H) (_ : IsScalarTower R W.CoordinateRing U)
   (_ : IsScalarTower V J H) (_ : IsScalarTower W.CoordinateRing J H) (_ : IsScalarTower W.CoordinateRing U H)
   (_ : IsLocalization.Away (traceFrobZ W * B) J) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J) (_ : IsLocalization.Away (traceFrobY W * E) J) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away D U) (_ : IsLocalization.Away ((traceFrobY W * E)*D) H),
    ∃ (a : W.CoordinateRing →ₐ[R] U) (b : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H),
      (∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (a x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (b y)) ∧
      ∃ (jU : U →ₐ[R] M) (jV : V →ₐ[R] M) (jH : H →ₐ[R] M),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = u₀ (i x)) ∧ (∀ y, jV (b y) = u₀ (g y)) ∧ (∀ z, jH (h z) = u₀ (f z)) ∧
      (∀ x, jU (a x) = u₀ (algebraMap (W.map (algebraMap R K)).CoordinateRing M
        ((traceCurveExtension W K).affine x))) ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) := by
  obtain ⟨i',g',f',hi,hg,_,ia',_,hx',hy'',ht',hz',_,_,B',E',D',hb,he,hd,_,_,_,maps⟩ :=
    transport_integral_maps_opened (K:=K) W hy u₀ given
  have ei : i' = i := trace_transport_u_ext W _ _ (hx'.trans hx.symm) (hy''.trans hy'.symm)
  have eg : g' = g := trace_infinity_ext W _ _ (ht'.trans ht.symm) (hz'.trans hz.symm)
  subst i'
  subst g'
  have ef : f' = f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply AlgHom.ext
    exact fun x => (ia' x).trans (ia x).symm
  have eb : B' = B := hg (hb.trans hB.symm)
  have ee : E' = E := hi (he.trans hE.symm)
  have ed : D' = D := hi (hd.trans hD.symm)
  subst f'
  subst B'
  subst E'
  subst D'
  exact maps
#print axioms transport_integral_maps_chosen
end Q484.Crystal
