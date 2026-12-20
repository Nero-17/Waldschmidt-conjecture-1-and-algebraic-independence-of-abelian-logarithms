import Q484.HeightFull.RankArchTorusLongSlope
namespace Q484.Height
open Q484.HeightDisk Q484.Crystal Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData PowerSeries
open scoped Classical
variable {A F K : Type} [AddCommGroup A] [Field F] [NontriviallyNormedField K]
  [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K]
  {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}
set_option maxHeartbeats 2200000
theorem rankArchTorusDiskSlope (d : MarkedArchSigmaData τ g₂ x y S lg)
    (σ : F →+* K) (R a c : A) (hr : R ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hra : R+a ≠ 0) (hac : a+c ≠ 0) (ht : R+a+c ≠ 0)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic] (W T : PowerSeries K)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p K ≃+ H)
    (he : ∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val)
    (z q : parameterDisk p K) (P : A →+ E.toAffine.Point) (inj : Function.Injective P)
    (hz : P a = (e z).val) (hq : P c = (e q).val)
    (hg : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (BR Bs : K)
    (shift : Bs = BR + 0 - longL E W T (z+q).val -
      longDiskSlope E (P R) (longGroupPoint E W T (z+q).val)) :
    σ (algebraicSlope g₂ x y R a + algebraicSlope g₂ x y (R+a) c) =
      -(longL E W T z.val + longL E W T q.val + Bs - BR) := by
  have slope (u v : A) (hu : u ≠ 0) (hv : v ≠ 0) (hn : u+v ≠ 0) :
      longDiskSlope E (P u) (P v) = σ (algebraicSlope g₂ x y u v) := by
    apply rankArchTorusLongSlope σ g₂ x y u v E _ _ ((map_ne_zero_iff P inj).mpr hu)
      ((map_ne_zero_iff P inj).mpr hv) _ hg (hx u hu) (hy u hu) (hx v hv) (hy v hv)
    intro eq
    apply hn
    exact (map_eq_zero_iff P inj).mp (by rw [map_add,eq,neg_add_cancel])
  have hs : P (a+c) = (e (z+q)).val := by rw [map_add,hz,hq,map_add]; rfl
  apply rankArchTorusSlope d σ R a c hr ha hc hra hac ht _ _ (longL E W T (z+q).val) BR Bs
  · have h := (longDiskZeta E W T hw hflow H e he
      (zetaLaw p E W T h1 h2 h3 h4 h6 hw hflow)).2 z q
    rw [← hz,← hq,slope a c ha hc hac] at h
    exact h
  · rw [add_zero,← he,← hs,slope R (a+c) hr hac (by rwa [← add_assoc])] at shift
    exact shift
#print axioms rankArchTorusDiskSlope
end Q484.Height
