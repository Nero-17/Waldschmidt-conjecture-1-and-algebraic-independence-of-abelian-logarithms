import Q484.CrystalFull.JetSectionFinite
import Q484.CrystalFull.JetStandardRates

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve

variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    {Ω k : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [Field k]
    [DecidableEq Ω] [DecidableEq k]

set_option maxHeartbeats 3200000 in
theorem jetSection_standard_source
    (φ : F →+* K) (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0)
    (D : Derivation K Ω Ω) (ι : PowerSeries K →ₐ[K] Ω) (inj : Function.Injective ι)
    (diff : ∀ g, D (ι g) = ι (PowerSeries.derivative g))
    (W : WeierstrassCurve k) (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hA : Polynomial.aeval (ι PowerSeries.X) (A.map φ) = E.c₄/12)
    (hB : Polynomial.aeval (ι PowerSeries.X) (B.map φ) = E.c₆/216)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (large : 1 < m) (cop : Nat.Coprime m n)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (e : killedBy (n*m) E.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (r : E.toAffine.Point →+ W.toAffine.Point) (he : ∀ P, (e P).val = r P.val)
    (b : W.toAffine.Point → Ω)
    (src : ∀ T U, (n*m) • T = 0 → (n*m) • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords W.toAffine T false ≠ affineCoords W.toAffine U false →
      ∀ P Q, (n*m) • P = 0 → (n*m) • Q = 0 → r P = T → r Q = U →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2))
    (T : W.toAffine.Point) (ht : n • T = 0) (nt : T ≠ 0)
    (p : E.toAffine.Point) (hp : (n*m) • p = 0) (red : r p = T)
    (x y z : PowerSeries K)
    (hx : ι x = affineCoords E.toAffine p false + E.b₂/12)
    (hy : ι y = 2*affineCoords E.toAffine p true + E.a₁*affineCoords E.toAffine p false + E.a₃)
    (hb : ι z = b T) :
    let a := jetStandardBase (σ := σ) φ A B h
    Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point) x y z a.c a.B a.α a.β) := by
  intro a
  obtain ⟨U,V,hu,hU,hV,nu,nv⟩ := jetSection_auxiliary large card T ht nt
  have eq : jetSectionTorsion W E e U = p := by
    exact jetSection_injective r e he _ _ (e.symm U).property hp
      ((he _).symm.trans ((congrArg Subtype.val (e.apply_symm_apply U)).trans (hu.trans red.symm)))
  have hc : ι a.c = E.c₄/24 := by
    change ι (Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ) *
      PowerSeries.C (2:K)⁻¹) = _
    rw [map_mul,← Polynomial.aeval_algHom_apply,hA]
    have h2 : ι (PowerSeries.C (2:K)⁻¹) = (2:Ω)⁻¹ := by
      change ι (algebraMap K (PowerSeries K) (2:K)⁻¹) = _
      rw [AlgHom.commutes,map_inv₀,map_ofNat]
    rw [h2]
    ring
  have hb' : ι a.B = E.c₆/216 := by
    change ι (Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ)) = _
    rw [← Polynomial.aeval_algHom_apply,hB]
  have rates := jetStandard_rates (σ := σ) φ A B h D ι diff
  refine ⟨jetSection_marked E.toAffine (jetSectionTorsion W E e)
    (jetSectionTorsion_injective W E e) (fun P => b P.val) (jetSection_source_rep W E e r he b src)
    D ι.toRingHom inj diff x y z a.c a.B a.α a.β hc hb' n m hn hm cop U V hU hV nu nv
    ?_ ?_ ?_ rates.2.1 rates.2.2⟩
  · rw [eq]; exact hx
  · rw [eq]; exact hy
  · change ι z = b U.val
    rw [hu,hb]

end Q484.CrystalFull
