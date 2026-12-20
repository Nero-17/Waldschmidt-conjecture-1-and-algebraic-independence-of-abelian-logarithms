import Q484.Crystal.ExceptionDeuringGenericN7
import Q484.Crystal.ExceptionDeuringTargetRangeN7
import Q484.Crystal.ExceptionDeuringCrossPullN7
import Q484.Crystal.ExceptionDeuringJointOpensN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R)
local notation "G" => (W.map (algebraMap R K))
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "X₀" => traceGenericX G
local notation "Y₀" => traceGenericY G

variable (Z : WeierstrassCurve.Affine R)
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))
local notation "X₂" => traceGenericX (Z.map (algebraMap R K))
local notation "Y₂" => traceGenericY (Z.map (algebraMap R K))

theorem firstDeuringCrossMapsN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
    {d₀ e₀ b₀ : M} {n : ℕ}
    (given : TransportReferenceIntegral R X₀ Y₀ (m X₂) (m Y₂) d₀ e₀ b₀ n) :
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
    let S := Algebra.adjoin R ({X₀/Y₀,Y₀⁻¹} : Set M)
    ∃ (i : W.CoordinateRing →ₐ[R] M) (g : pdInfinityRing W →ₐ[R] M)
      (f : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x) ∧
      (∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x) ∧
      i (traceFrobX W) = X₀ ∧ i (traceFrobY W) = Y₀ ∧
      g (traceFrobT W) = X₀/Y₀ ∧ g (traceFrobZ W) = Y₀⁻¹ ∧ i.range = A ∧ g.range = S ∧
    ∃ (B : pdInfinityRing W) (E D : W.CoordinateRing),
      g B = b₀ ∧ i E = e₀ ∧ i D = d₀ ∧
      IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * E) D ∧
      traceTransportOverlapMap W B =
        (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
          traceTransportOverlapMap W (traceFrobZ W)^n ∧
      ∀ {U V J H : Type} [CommRing U] [CommRing V] [CommRing J] [CommRing H]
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
      ∃ (jU : U →ₐ[R] M) (jV : V →ₐ[R] M) (jH : H →ₐ[R] M),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) := by
  intro A S
  have den := firstDeuringDenominatorsN7 (K:=K) W hy given
  obtain ⟨xx,yy,d,e,b,rfl,rfl,rfl,hp,hc,eq,tt,zz,_,_⟩ := given
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov⟩ :=
    den
  have hd : d.val ≠ 0 := by
    intro bad
    letI : Algebra R (AlgebraicClosure K) := ((algebraMap K (AlgebraicClosure K)).comp
      (algebraMap R K)).toAlgebra
    apply transport_integral_maps_den_ne W (AlgebraicClosure K) E D cd
    apply hi
    rw [hD,bad,map_zero]
  obtain ⟨i₂,g₂,f₂,ia₂,ib₂,hx₂,hy₂',ht₂,hz₂,read₂⟩ :=
    firstDeuringTargetRangeN7 (K:=K) W Z hy₂ m
  obtain ⟨B',E',D',hB',hE',hD',cp',cd',ov',maps⟩ :=
    firstDeuringGenericN7 W i g f ia ib hi hg hf Z i₂ g₂ f₂ ia₂ ib₂ A S ri rg
      ⟨Y₀,Algebra.subset_adjoin (by simp)⟩ e d ⟨Y₀⁻¹,Algebra.subset_adjoin (by simp)⟩ b
      n hy' hz hc hp eq hd
      (by rw [hx₂]; exact xx) (by rw [hy₂']; exact yy)
      (by rw [ht₂]; exact tt) (by rw [hz₂]; exact zz)
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B',E',D',hB',hE',hD',cp',cd',ov',?_⟩
  intro U V J H
  intros
  have data := maps (U:=U) (V:=V) (J:=J) (H:=H)
  refine data.elim fun a z => z.elim fun q z => z.elim fun h z => ?_
  refine z.2.2.elim fun jU y => y.elim fun jV y => y.elim fun jH rest => ?_
  have read := transport_integral_maps_read (F:=K) W (fun _ => rfl) i hx hy'
  exact ⟨a,q,h,z.1,z.2.1,jU,jV,jH,rest.1,rest.2.1,rest.2.2.1,rest.2.2.2.1,rest.2.2.2.2.1,
    fun x => (rest.2.2.2.2.2.1 x).trans (read₂ x),fun x => (rest.2.2.2.1 x).trans (read x)⟩
#print axioms firstDeuringCrossMapsN7
end Q484.Crystal.NeroFirstCopy




