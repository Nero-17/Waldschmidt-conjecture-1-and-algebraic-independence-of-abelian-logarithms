import Q484.Crystal.ExceptionDeuringRealSourceN7
import Q484.Crystal.ExceptionDeuringRealOpenedN7
import Q484.Crystal.ExceptionDeuringSourceCoordinatesN7
import Q484.Crystal.ExceptionDeuringAffineRealN7
import Q484.Crystal.ExceptionDeuringCrossMapsN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 12000000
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

theorem firstDeuringRealAffineRepN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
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
    ∀ result : Prop, (∀ {V J U H : Type} [CommRing V] [CommRing J] [CommRing U] [CommRing H]
   [Algebra R V] [Algebra R J] [Algebra R U] [Algebra R H]
   [Algebra W.CoordinateRing J] [Algebra (pdInfinityRing W) J] [Algebra V J]
   [Algebra (pdAffineIntersection W) J] [Algebra (pdInfinityRing W) V]
   [IsScalarTower R V J] [IsScalarTower R W.CoordinateRing J] [IsScalarTower R (pdInfinityRing W) J] [IsScalarTower R (pdAffineIntersection W) J] [IsScalarTower R (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J] [IsScalarTower (pdInfinityRing W) V J]
   [Algebra V H] [Algebra W.CoordinateRing H] [Algebra U H] [Algebra J H] [Algebra W.CoordinateRing U]
   [IsScalarTower R V H] [IsScalarTower R W.CoordinateRing H] [IsScalarTower R U H]
   [IsScalarTower R J H] [IsScalarTower R W.CoordinateRing U]
   [IsScalarTower V J H] [IsScalarTower W.CoordinateRing J H] [IsScalarTower W.CoordinateRing U H]
   [IsLocalization.Away (traceFrobZ W * B) J] [IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) J] [IsLocalization.Away (traceFrobY W * E) J] [IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * E)) H] [IsLocalization.Away B V] [IsLocalization.Away D U] [IsLocalization.Away ((traceFrobY W * E)*D) H]
      (a : Z.CoordinateRing →ₐ[R] U) (b : pdInfinityRing Z →ₐ[R] V)
      (h : pdAffineIntersection Z →ₐ[R] H)
      (ha : ∀ x, h (algebraMap Z.CoordinateRing (pdAffineIntersection Z) x) = algebraMap U H (a x))
      (hb : ∀ y, h (algebraMap (pdInfinityRing Z) (pdAffineIntersection Z) y) = algebraMap V H (b y))
      (j : U →ₐ[R] M), Function.Injective j →
      (∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
        ((traceCurveExtension Z K).affine x))) →
      (∀ x, j (algebraMap W.CoordinateRing U x) =
        algebraMap (W.map (algebraMap R K)).CoordinateRing M ((traceCurveExtension W K).affine x)) →
      (∃ poly : W.CoordinateRing → MvPolynomial (Fin 2) R,
        (∀ z, MvPolynomial.eval₂Hom (algebraMap R U)
          ![algebraMap W.CoordinateRing U (traceFrobX W),
            algebraMap W.CoordinateRing U (traceFrobY W)] (poly z) =
          algebraMap W.CoordinateRing U z) ∧
        ∀ {L : Type} [Field L] [Algebra R L] (v : A →ₐ[R] L)
          (d : A), d.val = d₀ → v d ≠ 0 →
        ∃ s : U →+* L,
          (∀ z (r : A), j (algebraMap W.CoordinateRing U z) = r.val →
            s (algebraMap W.CoordinateRing U z) = v r) ∧
          (∀ x y : A, X₀ = x.val → Y₀ = y.val →
            ∀ z, s (algebraMap W.CoordinateRing U z) =
              MvPolynomial.eval₂Hom (algebraMap R L) ![v x,v y] (poly z)) ∧
          ∀ (w : Fin 2 → L) (den num : Fin 2 → A),
          (∀ l, v (den l) ≠ 0) →
          (den 0).val * m X₂ = (num 0).val →
          (den 1).val * m Y₂ = (num 1).val →
          (∀ l, v (den l) * w l = v (num l)) →
          s (a (traceFrobX Z)) = w 0 ∧ s (a (traceFrobY Z)) = w 1) → result) → result := by
  intro A S
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,maps⟩ :=
    firstDeuringRealSourceN7 (K:=K) W Z hy hy₂ m given
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro result use
  apply maps result
  intro V J U H
  intros
  rename_i a b h ha hb j inj hjf hj read
  refine use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb j inj hjf hj ?_
  obtain ⟨jx,jy⟩ := firstDeuringSourceCoordinatesN7 (K:=K) W j hj
  let u := IsScalarTower.toAlgHom R W.CoordinateRing U
  have eq : j.comp u = i :=
    trace_transport_u_ext W _ _ (jx.trans hx.symm) (jy.trans hy'.symm)
  let ev : MvPolynomial (Fin 2) R →ₐ[R] U :=
    MvPolynomial.aeval ![u (traceFrobX W), u (traceFrobY W)]
  have cover : A ≤ (j.comp ev).range := by
    apply Algebra.adjoin_le
    intro t ht'
    rcases Set.mem_insert_iff.mp ht' with rfl | ht'
    · refine ⟨MvPolynomial.X 0,?_⟩
      change j (MvPolynomial.aeval (R := R) ![u (traceFrobX W), u (traceFrobY W)]
        (MvPolynomial.X (0 : Fin 2))) = X₀
      rw [MvPolynomial.aeval_X]
      exact jx
    · obtain rfl := Set.mem_singleton_iff.mp ht'
      refine ⟨MvPolynomial.X 1,?_⟩
      change j (MvPolynomial.aeval (R := R) ![u (traceFrobX W), u (traceFrobY W)]
        (MvPolynomial.X (1 : Fin 2))) = Y₀
      rw [MvPolynomial.aeval_X]
      exact jy
  have reps : ∀ z : W.CoordinateRing, ∃ p : MvPolynomial (Fin 2) R, ev p = u z := by
    intro z
    have mem : i z ∈ A := by
      rw [← (show i.range = A from ri)]
      exact ⟨z,rfl⟩
    obtain ⟨p,hp⟩ := cover mem
    exact ⟨p,inj (hp.trans (DFunLike.congr_fun eq z).symm)⟩
  choose poly hpoly using reps
  refine ⟨poly,hpoly,?_⟩
  intro L _ _ v d hd nz
  obtain ⟨s,rep,eval,readout⟩ := read v d hd nz
  refine ⟨s,rep,?_,readout⟩
  intro x y ex ey z
  exact (congrArg s (hpoly z).symm).trans (eval x y ex ey (poly z))

#print axioms firstDeuringRealAffineRepN7
end Q484.Crystal.NeroFirstCopy
