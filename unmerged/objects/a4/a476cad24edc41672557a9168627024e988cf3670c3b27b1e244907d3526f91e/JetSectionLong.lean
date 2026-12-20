import Q484.CrystalFull.JetSectionStandard
import Q484.CrystalFull.JetLongSeries
import Q484.CrystalFull.JetLabelLift

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height WeierstrassCurve

variable {σ F K R : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K] [CommRing R]
    {Ω k : Type} [Field Ω] [CharZero Ω] [Algebra K Ω] [Field k]
    [DecidableEq Ω] [DecidableEq k]

theorem jetSection_long_map (i : R →+* K) (ι : PowerSeries K →ₐ[K] Ω)
    (s : PowerSeries R) : ι (jetLongSeries i s) = ι (PowerSeries.map i s) / 12 := by
  rw [jetLongSeries,map_mul,div_eq_mul_inv]
  have h : ι (PowerSeries.C (12:K)⁻¹) = (12:Ω)⁻¹ := by
    change ι (algebraMap K (PowerSeries K) (12:K)⁻¹) = _
    rw [AlgHom.commutes,map_inv₀,map_ofNat]
  rw [h]

set_option maxHeartbeats 3600000 in
theorem jetSection_long_source
    (φ : F →+* K) (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0)
    (D : Derivation K Ω Ω) (ι : PowerSeries K →ₐ[K] Ω) (inj : Function.Injective ι)
    (diff : ∀ g, D (ι g) = ι (PowerSeries.derivative g))
    (W : WeierstrassCurve k) (E : WeierstrassCurve Ω) [E.IsElliptic]
    (hA : Polynomial.aeval (ι PowerSeries.X) (A.map φ) = E.c₄/12)
    (hB : Polynomial.aeval (ι PowerSeries.X) (B.map φ) = E.c₆/216)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (large : 1 < m) (cop : Nat.Coprime m n)
    (card : Nat.card {P : W.toAffine.Point // m • P = 0} = m^2)
    (e : killedBy (n*m) E.toAffine.Point ≃+ killedBy (n*m) W.toAffine.Point)
    (r : E.toAffine.Point → W.toAffine.Point) (he : ∀ P, (e P).val = r P.val)
    (b : W.toAffine.Point → Ω)
    (src : ∀ T U, (n*m) • T = 0 → (n*m) • U = 0 → T ≠ 0 → U ≠ 0 →
      affineCoords W.toAffine T false ≠ affineCoords W.toAffine U false →
      TraceSlopeRep E.toAffine (affineCoords E.toAffine (jetLabelPoint e T) false)
        (affineCoords E.toAffine (jetLabelPoint e T) true)
        (affineCoords E.toAffine (jetLabelPoint e U) false)
        (affineCoords E.toAffine (jetLabelPoint e U) true)
        (b T-E.a₁/2) (b U-E.a₁/2) (b (T+U)-E.a₁/2))
    (T : W.toAffine.Point) (ht : n • T = 0) (nt : T ≠ 0)
    (i : R →+* K) (a₁ a₃ b₂ x y d : PowerSeries R)
    (ha₁ : ι (PowerSeries.map i a₁) = E.a₁) (ha₃ : ι (PowerSeries.map i a₃) = E.a₃)
    (hb₂ : ι (PowerSeries.map i b₂) = E.b₂)
    (hx : ι (PowerSeries.map i x) = affineCoords E.toAffine (jetLabelPoint e T) false)
    (hy : ι (PowerSeries.map i y) = affineCoords E.toAffine (jetLabelPoint e T) true)
    (hd : ι (PowerSeries.map i d) = b T-E.a₁/2) :
    let a := jetStandardBase (σ := σ) φ A B h
    let z := jetLongSeries i ∘ jetLongNumerator a₁ a₃ b₂ x y d
    Nonempty (JetMarkedSection K Ω (killedBy (n*m) W.toAffine.Point)
      (z 0) (z 1) (z 2) a.c a.B a.α a.β) := by
  intro a z
  have hT : (n*m) • T = 0 := by rw [mul_nsmul,ht,smul_zero]
  obtain ⟨hp,red⟩ := jetLabelPoint_of_spec e he T hT
  have unique (U : W.toAffine.Point) (hu : (n*m) • U = 0)
      (P : E.toAffine.Point) (hP : (n*m) • P = 0) (hr : r P = U) : P = jetLabelPoint e U := by
    obtain ⟨h₁,h₂⟩ := jetLabelPoint_of_spec e he U hu
    exact jetLabelInj_of_spec e he _ _ hP h₁ (hr.trans h₂.symm)
  refine jetSection_standard_source (σ := σ) φ A B h D ι inj diff W E hA hB n m hn hm
    large cop card e r he b ?_ T ht nt _ hp red (z 0) (z 1) (z 2) ?_ ?_ ?_
  · intro U V hu hv nu nv sep P Q hP hQ hr hs
    rw [unique U hu P hP hr,unique V hv Q hQ hs]
    exact src U V hu hv nu nv sep
  · change ι (jetLongSeries i (12*x+b₂)) = _
    rw [jetSection_long_map,map_add,map_mul,map_ofNat,map_add,map_mul,map_ofNat,hx,hb₂]
    ring
  · change ι (jetLongSeries i (12*(2*y+a₁*x+a₃))) = _
    simp only [jetSection_long_map,map_add,map_mul,map_ofNat,ha₁,ha₃,hx,hy]
    ring
  · change ι (jetLongSeries i (12*d+6*a₁)) = _
    simp only [jetSection_long_map,map_add,map_mul,map_ofNat,ha₁,hd]
    ring

end Q484.CrystalFull

