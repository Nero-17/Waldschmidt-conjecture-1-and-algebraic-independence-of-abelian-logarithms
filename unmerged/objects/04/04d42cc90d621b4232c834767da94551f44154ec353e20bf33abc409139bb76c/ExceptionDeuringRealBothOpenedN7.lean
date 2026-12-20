import Q484.Crystal.ExceptionDeuringRealPairIdentifyN7
import Q484.Crystal.ExceptionDeuringRealOpenedN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
section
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


def firstDeuringOpenedDataN7 (m : N →ₐ[K] M)
    (B : pdInfinityRing W) (E D : W.CoordinateRing) : Prop :=
    let A := Algebra.adjoin R ({X₀,Y₀} : Set M)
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
        readT (s (a (traceFrobY Z))) = readT (q (w 1))) → result) → result
end
open Q484.CrystalFull
theorem firstDeuringRealBothOpenedN7
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve.Affine R)
    (Z : WeierstrassCurve.Affine R) (hZ : (traceGenericY (Z.map (algebraMap R K))) ≠ 0) (m : ((Z.map (algebraMap R K)).FunctionField) →ₐ[K] ((W.map (algebraMap R K)).FunctionField))
    {R₂ K₂ : Type} [CommRing R₂] [IsDomain R₂] [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (W₂ : WeierstrassCurve.Affine R₂)
    (Z₂ : WeierstrassCurve.Affine R₂) (hZ₂ : (traceGenericY (Z₂.map (algebraMap R₂ K₂))) ≠ 0) (m₂ : ((Z₂.map (algebraMap R₂ K₂)).FunctionField) →ₐ[K₂] ((W₂.map (algebraMap R₂ K₂)).FunctionField))
    {k H : Type*} [Field k] [Field H] [Algebra k H] {L J : Subalgebra k H} (Y : H) :
    ∀ (f : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField))) →+* L) (g : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField))) →+* J) , (traceGenericY (W.map (algebraMap R K))) ≠ 0 →
    ∀ (f₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) →+* L) (g₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) →+* J) , (traceGenericY (W₂.map (algebraMap R₂ K₂))) ≠ 0 →
    (∀ (n : ℕ) (a : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField)))) (b : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField)))), a.val = (traceGenericY (W.map (algebraMap R K))) ^ n * b.val →
      (f a : H) = Y ^ n * (g b : H)) →
    (∀ (n : ℕ) (a : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))) (b : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))), a.val = (traceGenericY (W₂.map (algebraMap R₂ K₂))) ^ n * b.val →
      (f₂ a : H) = Y ^ n * (g₂ b : H)) →
    ∀ (d e : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField)))) (b : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField)))) (d₂ e₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))) (b₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))) (n : ℕ),
    f d = f₂ d₂ → f d ≠ 0 → g b = g₂ b₂ → f e = f₂ e₂ →
    TransportReferenceIntegral R (traceGenericX (W.map (algebraMap R K))) (traceGenericY (W.map (algebraMap R K))) (m (traceGenericX (Z.map (algebraMap R K)))) (m (traceGenericY (Z.map (algebraMap R K)))) d.val e.val b.val n →
    TransportReferenceIntegral R₂ (traceGenericX (W₂.map (algebraMap R₂ K₂))) (traceGenericY (W₂.map (algebraMap R₂ K₂))) (m₂ (traceGenericX (Z₂.map (algebraMap R₂ K₂)))) (m₂ (traceGenericY (Z₂.map (algebraMap R₂ K₂)))) d₂.val e₂.val b₂.val n →
    ∃ (red : ((W.map (algebraMap R K)).FunctionField) → H),
    ∃ (red₂ : ((W₂.map (algebraMap R₂ K₂)).FunctionField) → H),
    ∃ (i : W.CoordinateRing →ₐ[R] ((W.map (algebraMap R K)).FunctionField)) (j : pdInfinityRing W →ₐ[R] ((W.map (algebraMap R K)).FunctionField))
      (B : pdInfinityRing W) (E D : W.CoordinateRing),
    ∃ (i₂ : W₂.CoordinateRing →ₐ[R₂] ((W₂.map (algebraMap R₂ K₂)).FunctionField)) (j₂ : pdInfinityRing W₂ →ₐ[R₂] ((W₂.map (algebraMap R₂ K₂)).FunctionField))
      (B₂ : pdInfinityRing W₂) (E₂ D₂ : W₂.CoordinateRing),
    (∀ a : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField))), red a.val = (f a : H)) ∧
    (∀ a : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField))), red a.val = (g a : H)) ∧
    (∀ a : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))), red₂ a.val = (f₂ a : H)) ∧
    (∀ a : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))), red₂ a.val = (g₂ a : H)) ∧
    firstDeuringOpenedDataN7 (K:=K) W Z m B E D ∧
    firstDeuringOpenedDataN7 (K:=K₂) W₂ Z₂ m₂ B₂ E₂ D₂ ∧
    red (j B) = red₂ (j₂ B₂) ∧ red (i E) = red₂ (i₂ E₂) ∧ red (i D) = red₂ (i₂ D₂) ∧
    red d.val ≠ 0 ∧
    f d = f₂ d₂ ∧ f d ≠ 0 ∧ g b = g₂ b₂ ∧ f e = f₂ e₂ ∧
    Function.Injective i ∧ Function.Injective j ∧
    i (traceFrobX W) = (traceGenericX (W.map (algebraMap R K))) ∧ i (traceFrobY W) = (traceGenericY (W.map (algebraMap R K))) ∧
    j (traceFrobT W) = (traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))) ∧ j (traceFrobZ W) = (traceGenericY (W.map (algebraMap R K)))⁻¹ ∧ i.range = (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField))) ∧ j.range = (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField))) ∧
    Function.Injective i₂ ∧ Function.Injective j₂ ∧
    i₂ (traceFrobX W₂) = (traceGenericX (W₂.map (algebraMap R₂ K₂))) ∧ i₂ (traceFrobY W₂) = (traceGenericY (W₂.map (algebraMap R₂ K₂))) ∧
    j₂ (traceFrobT W₂) = (traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))) ∧ j₂ (traceFrobZ W₂) = (traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹ ∧ i₂.range = (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) ∧ j₂.range = (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) ∧
    j B = b.val ∧ i E = e.val ∧ i D = d.val ∧ IsCoprime (traceFrobZ W) B ∧
    IsCoprime (traceFrobY W * E) D ∧
    traceTransportOverlapMap W B = (algebraMap W.CoordinateRing (pdAffineIntersection W) E)^3 *
      traceTransportOverlapMap W (traceFrobZ W)^n ∧
    j₂ B₂ = b₂.val ∧ i₂ E₂ = e₂.val ∧ i₂ D₂ = d₂.val ∧ IsCoprime (traceFrobZ W₂) B₂ ∧
    IsCoprime (traceFrobY W₂ * E₂) D₂ ∧
    traceTransportOverlapMap W₂ B₂ = (algebraMap W₂.CoordinateRing (pdAffineIntersection W₂) E₂)^3 *
      traceTransportOverlapMap W₂ (traceFrobZ W₂)^n := by

  intro f g hy f₂ g₂ hy₂ compat compat₂
  intro d e b d₂ e₂ b₂ n hd hn hb he left right

  obtain ⟨iRed,jRed,i,j,B,E,D,i₂,j₂,B₂,E₂,D₂,ra,rs,ra₂,rs₂,identify,identify₂,rb,re,rd,nz,
    hdf,hnf,hbf,hef,hi,hj,ix,iy,jt,jz,ri,rj,hi₂,hj₂,ix₂,iy₂,jt₂,jz₂,ri₂,rj₂,
    hB,hE,hD,cp,cd,ov,hB₂,hE₂,hD₂,cp₂,cd₂,ov₂⟩ :=
    firstDeuringRealPairIdentifyN7 (K:=K) (K₂:=K₂) W W₂ Y f g (m (traceGenericX (Z.map (algebraMap R K)))) (m (traceGenericY (Z.map (algebraMap R K)))) hy f₂ g₂ (m₂ (traceGenericX (Z₂.map (algebraMap R₂ K₂)))) (m₂ (traceGenericY (Z₂.map (algebraMap R₂ K₂)))) hy₂
      compat compat₂ d e b d₂ e₂ b₂ n hd hn hb he left right

  have op : firstDeuringOpenedDataN7 (K:=K) W Z m B E D := by
    obtain ⟨a,c,_,_,_,_,_,_,ax,ay,ct,cz,_,_,U,V,T,ub,ve,td,_,_,_,opened⟩ :=
      firstDeuringRealOpenedN7 (K:=K) W Z hy hZ m left
    obtain ⟨_,_,hu,hv,hw,_⟩ := identify a c U V T (ax.trans ix.symm) (ay.trans iy.symm)
      (ct.trans jt.symm) (cz.trans jz.symm) ub ve td
    subst U
    subst V
    subst T
    exact opened

  have op₂ : firstDeuringOpenedDataN7 (K:=K₂) W₂ Z₂ m₂ B₂ E₂ D₂ := by
    obtain ⟨a,c,_,_,_,_,_,_,ax,ay,ct,cz,_,_,U,V,T,ub,ve,td,_,_,_,opened⟩ :=
      firstDeuringRealOpenedN7 (K:=K₂) W₂ Z₂ hy₂ hZ₂ m₂ right
    obtain ⟨_,_,hu,hv,hw,_⟩ := identify₂ a c U V T (ax.trans ix₂.symm) (ay.trans iy₂.symm)
      (ct.trans jt₂.symm) (cz.trans jz₂.symm) ub ve td
    subst U
    subst V
    subst T
    exact opened

  exact ⟨iRed,jRed,i,j,B,E,D,i₂,j₂,B₂,E₂,D₂,ra,rs,ra₂,rs₂,op,op₂,rb,re,rd,nz,
    hdf,hnf,hbf,hef,hi,hj,ix,iy,jt,jz,ri,rj,hi₂,hj₂,ix₂,iy₂,jt₂,jz₂,ri₂,rj₂,
    hB,hE,hD,cp,cd,ov,hB₂,hE₂,hD₂,cp₂,cd₂,ov₂⟩
#print axioms firstDeuringRealBothOpenedN7
end Q484.Crystal.NeroFirstCopy
