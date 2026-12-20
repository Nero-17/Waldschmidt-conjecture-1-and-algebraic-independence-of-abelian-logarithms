import Q484.Crystal.ExceptionDeuringJointSpecialN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem firstDeuringPairDenN7
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve.Affine R)
    {R₂ K₂ : Type} [CommRing R₂] [IsDomain R₂] [Field K₂] [Algebra R₂ K₂] [IsFractionRing R₂ K₂]
    (W₂ : WeierstrassCurve.Affine R₂)
    {L J : Type*} [CommRing L] [CommRing J] :
    ∀ (f : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField))) →+* L) (g : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField))) →+* J) (p q : ((W.map (algebraMap R K)).FunctionField)), (traceGenericY (W.map (algebraMap R K))) ≠ 0 →
    ∀ (f₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) →+* L) (g₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField))) →+* J) (p₂ q₂ : ((W₂.map (algebraMap R₂ K₂)).FunctionField)), (traceGenericY (W₂.map (algebraMap R₂ K₂))) ≠ 0 →
    ∀ (d e : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))} : Set ((W.map (algebraMap R K)).FunctionField)))) (b : (Algebra.adjoin R ({(traceGenericX (W.map (algebraMap R K)))/(traceGenericY (W.map (algebraMap R K))),(traceGenericY (W.map (algebraMap R K)))⁻¹} : Set ((W.map (algebraMap R K)).FunctionField)))) (d₂ e₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))) (b₂ : (Algebra.adjoin R₂ ({(traceGenericX (W₂.map (algebraMap R₂ K₂)))/(traceGenericY (W₂.map (algebraMap R₂ K₂))),(traceGenericY (W₂.map (algebraMap R₂ K₂)))⁻¹} : Set ((W₂.map (algebraMap R₂ K₂)).FunctionField)))) (n : ℕ),
    f d = f₂ d₂ → f d ≠ 0 → g b = g₂ b₂ → f e = f₂ e₂ →
    TransportReferenceIntegral R (traceGenericX (W.map (algebraMap R K))) (traceGenericY (W.map (algebraMap R K))) p q d.val e.val b.val n →
    TransportReferenceIntegral R₂ (traceGenericX (W₂.map (algebraMap R₂ K₂))) (traceGenericY (W₂.map (algebraMap R₂ K₂))) p₂ q₂ d₂.val e₂.val b₂.val n →
    ∃ (i : W.CoordinateRing →ₐ[R] ((W.map (algebraMap R K)).FunctionField)) (j : pdInfinityRing W →ₐ[R] ((W.map (algebraMap R K)).FunctionField))
      (B : pdInfinityRing W) (E D : W.CoordinateRing),
    ∃ (i₂ : W₂.CoordinateRing →ₐ[R₂] ((W₂.map (algebraMap R₂ K₂)).FunctionField)) (j₂ : pdInfinityRing W₂ →ₐ[R₂] ((W₂.map (algebraMap R₂ K₂)).FunctionField))
      (B₂ : pdInfinityRing W₂) (E₂ D₂ : W₂.CoordinateRing),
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
  intro f g p q hy f₂ g₂ p₂ q₂ hy₂
  intro d e b d₂ e₂ b₂ n hd hn hb he left right
  obtain ⟨i,j,_,hi,hj,_,_,_,ix,iy,jt,jz,ri,rj,B,E,D,hB,hE,hD,cp,cd,ov⟩ :=
    firstDeuringDenominatorsN7 (K:=K) W hy left
  obtain ⟨i₂,j₂,_,hi₂,hj₂,_,_,_,ix₂,iy₂,jt₂,jz₂,ri₂,rj₂,B₂,E₂,D₂,hB₂,hE₂,hD₂,cp₂,cd₂,ov₂⟩ :=
    firstDeuringDenominatorsN7 (K:=K₂) W₂ hy₂ right
  exact ⟨i,j,B,E,D,i₂,j₂,B₂,E₂,D₂,hd,hn,hb,he,hi,hj,ix,iy,jt,jz,ri,rj,hi₂,hj₂,ix₂,iy₂,jt₂,jz₂,ri₂,rj₂,hB,hE,hD,cp,cd,ov,hB₂,hE₂,hD₂,cp₂,cd₂,ov₂⟩
#print axioms firstDeuringPairDenN7
end Q484.Crystal.NeroFirstCopy


