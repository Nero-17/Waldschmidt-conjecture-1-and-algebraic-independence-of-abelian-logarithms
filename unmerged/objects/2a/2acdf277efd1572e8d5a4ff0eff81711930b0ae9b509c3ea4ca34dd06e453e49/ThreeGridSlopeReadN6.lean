import Q484.MixedSlots.ThreeGridBetaRead
namespace Q484.ChartPhysical
open Q484.Crystal Q484.Height Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 2500000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

theorem threeGridSlopeReadN6 (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z : D.toAffine.Point → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      ℘[L] (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
      ℘'[L] (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃)) :
    ∃ b : D.toAffine.Point → F, JetModelSlopeLaw D E e b ∧
    ∀ T, N • T = 0 → T ≠ 0 →
    ∀ (φ : F →+* ℂ) (P : PeriodPair)
    (sec : ∀ u ∉ P.lattice, ∀ w ∉ P.lattice, ℘[P] u ≠ ℘[P] w →
      ℘[P] (u+w) = ((℘'[P] u-℘'[P] w)/(2*(℘[P] u-℘[P] w)))^2 - ℘[P] u - ℘[P] w)
    (x : D.toAffine.Point → ℂ) (η : P.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ P.lattice, ∀ v : P.lattice.toAddSubgroup,
      tracePeriodZeta P (u+v.val) = tracePeriodZeta P u + η v)
    (sum : ∀ U V, N • U = 0 → N • V = 0 → x U + x V - x (U+V) ∈ P.lattice)
    (nz : ∀ U, N • U = 0 → U ≠ 0 → x U ∉ P.lattice)
    (xy : ∀ U, N • U = 0 → U ≠ 0 →
      ℘[P] (x U) = φ (affineCoords E.toAffine (jetLabelPoint e U) false + E.b₂/12) ∧
      ℘'[P] (x U) = φ (2*affineCoords E.toAffine (jetLabelPoint e U) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e U) false + E.a₃))
    (v : P.lattice.toAddSubgroup), v.val = N • x T →
      φ (b T) = η v / N - tracePeriodZeta P (x T) := by
  obtain ⟨η,t,b,quasi,ht,hb,law⟩ := jetModelSlopePeriod D E e pos card j L secant z add mem coords
  refine ⟨b,law,?_⟩
  intro T hT nt
  let X := fun U => affineCoords E.toAffine (jetLabelPoint e U) false + E.b₂/12
  let Y := fun U => 2*affineCoords E.toAffine (jetLabelPoint e U) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e U) false + E.a₃
  have sep (U) (hu : N • U = 0) (nu : U ≠ 0) (ne : U ≠ T) (nn : U ≠ -T) : X U ≠ X T := by
    intro he
    exact jetModelSlope_sep D E e U T hu hT nu nt
      (fun h => ((trace_slope_coordinate_iff D.toAffine U T nu nt).mp h).elim (fun h => ne h.symm) (fun h => nn (by rw [h,neg_neg])))
      (add_right_cancel he)
  obtain ⟨β,hβ⟩ := threeGridBetaRead card pos X Y T hT nt sep
  obtain ⟨v,hv,he⟩ := ht T hT
  have eq : b T = β := by
    apply j.injective
    rw [hb T hT nt,hβ j L secant z η quasi add mem coords v hv,← he,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
  rw [eq]
  exact hβ
#print axioms threeGridSlopeReadN6
end Q484.ChartPhysical
