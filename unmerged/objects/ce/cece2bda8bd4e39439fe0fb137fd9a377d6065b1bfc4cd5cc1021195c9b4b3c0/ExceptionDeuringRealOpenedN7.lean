import Q484.Crystal.ExceptionDeuringAffineRealN7
import Q484.Crystal.ExceptionDeuringCrossOpenedN7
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

theorem firstDeuringRealOpenedN7 (hy : Y₀ ≠ 0) (hy₂ : Y₂ ≠ 0) (m : N →ₐ[K] M)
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
      (∀ {L T P : Type} [Field L] [Algebra R L] [CommRing T] [CommRing P]
        (v : A →ₐ[R] L) (s : U →+* T) (q : P →+* T) (readT : T →+* L),
        (∀ o, readT (s (algebraMap W.CoordinateRing U (algebraMap R W.CoordinateRing o))) =
          algebraMap R L o) →
        (∀ d : A, X₀ = d.val → readT (s (algebraMap W.CoordinateRing U (traceFrobX W))) = v d) →
        (∀ d : A, Y₀ = d.val → readT (s (algebraMap W.CoordinateRing U (traceFrobY W))) = v d) →
        ∀ (w : Fin 2 → P) (den num : Fin 2 → A),
        (∀ l, v (den l) ≠ 0) →
        (den 0).val * m X₂ = (num 0).val →
        (den 1).val * m Y₂ = (num 1).val →
        (∀ l, v (den l) * readT (q (w l)) = v (num l)) →
        readT (s (a (traceFrobX Z))) = readT (q (w 0)) ∧
        readT (s (a (traceFrobY Z))) = readT (q (w 1))) → result) → result := by
  intro A S
  obtain ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,maps⟩ :=
    firstDeuringCrossOpenedN7 (K:=K) W Z hy hy₂ m given
  refine ⟨i,g,f,hi,hg,hf,ia,ib,hx,hy',ht,hz,ri,rg,B,E,D,hB,hE,hD,cp,cd,ov,?_⟩
  intro result use
  apply maps result
  intro V J U H
  intros
  rename_i a b h ha hb j inj hjf hj
  refine use (V:=V) (J:=J) (U:=U) (H:=H) a b h ha hb j inj hjf hj ?_
  intro L T P _ _ _ _ v s q readT hc rx ry w den num unit gx gy special
  have eq : j.comp (IsScalarTower.toAlgHom R W.CoordinateRing U) = i := by
    apply trace_transport_u_ext W
    · change j (algebraMap W.CoordinateRing U (traceFrobX W)) = i (traceFrobX W)
      rw [hj, (traceCurveExtension W K).x, hx]
      <;> rfl
    · change j (algebraMap W.CoordinateRing U (traceFrobY W)) = i (traceFrobY W)
      rw [hj, (traceCurveExtension W K).y, hy']
      <;> rfl
  have gen : ∀ x, j (algebraMap W.CoordinateRing U x) = i x :=
    fun x => DFunLike.congr_fun eq x
  exact firstDeuringAffineRealN7 W Z i A ri v (algebraMap W.CoordinateRing U)
    m a j inj gen hjf s q readT hc
    (fun d hd => rx d (hx.symm.trans hd)) (fun d hd => ry d (hy'.symm.trans hd))
    w den num unit gx gy special

#print axioms firstDeuringRealOpenedN7
end Q484.Crystal.NeroFirstCopy
