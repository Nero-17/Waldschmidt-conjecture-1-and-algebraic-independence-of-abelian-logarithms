import Q484.JointCrystal.ManyPairSlopeUnique
open scoped PeriodPair
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1500000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
theorem manyPairSlopeVector (pos : 0 < N)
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
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃))
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0)
    {M : Type} [Field M] (τ : M →+* ℂ) (v : M) (s : ℂ)
    (hv : τ v = s - tracePeriodZeta L (z T))
    (hs : tracePeriodZeta L (z T + N • z T) = tracePeriodZeta L (z T) + (N:ℂ)*s) :
    j (b T) = τ v := by
  obtain ⟨η,t,c,quasi,period,expr,hc⟩ := jetModelSlopePeriod D E e pos card j L secant z add mem coords
  obtain ⟨w,hw,he⟩ := period T ht
  have h := quasi (z T) (mem T ht nt) w
  rw [hw,hs,← he] at h
  have eq : s = t T := mul_left_cancel₀ (Nat.cast_ne_zero.mpr pos.ne') (add_left_cancel h)
  rw [manyPairSlopeUnique D E e pos card b c law hc T ht nt,expr T ht nt,hv,eq]
#print axioms manyPairSlopeVector
end Q484.JointCrystal
