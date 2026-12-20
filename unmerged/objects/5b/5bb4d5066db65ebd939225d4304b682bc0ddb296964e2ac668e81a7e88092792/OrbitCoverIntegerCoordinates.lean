import Q484.HeightFull.OrbitCoverInteger

namespace Q484.Height
variable {I E T Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup T]
  [Group Γ] [DistribMulAction Γ E] (N : ℕ) [NeZero N] (P Q : E) (hQ : N • Q = P)
  (fixed : ∀ g : Γ, g • P = P)
  (basis : killedBy N E ≃+ TorsionCoords I N)
  (tower : E →+ T) (q : T) (basisL : killedBy N T ≃+ TorsionCoords I N)
  (eqQ : tower Q = q)
  (eqBasis : ∀ z, basis z = basisL (torsionProjection N tower z))


variable {A B C L : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Field L] [Algebra L ℂ] [IsAlgClosed L]
    {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
    (p : ∀ j, H j →+ B) (e : T ≃+ fibreGroup p) (identify : B ≃+ A)
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)
    (b : I → A) (w : I → ℂ) (hb : ∀ i, ι (b i) = u (N • w i))
    (ψ : ∀ j : PairIndex I, H j ≃+ D.H (b j.val.2))
    (hp : ∀ j y, D.π (b j.val.2) (ψ j y) = identify (p j y))
    (hq : ∀ i, ι (identify ((e q).val.1 i)) = u (w i))
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    (row : ∀ x i, (e (basisL.symm x).val).val.1 i = (β.symm (x.1 i)).val)
    (period : ∀ v : ℤ × ℤ, ι (identify (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) =
      u (Λ v / N))
    (center : ∀ (x : TorsionCoords I N) (j : PairIndex I) v,
      ι (identify (β.symm (x.1 j.val.1)).val) = u (Λ v / N) →
        V.value (b j.val.2) (ψ j ((e (basisL.symm x).val).val.2 j)) (Λ v / N)
          (N • w j.val.2) =
        Complex.exp (-(η v * w j.val.2)) *
          algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (x.2 j)).val.toMul : L))

theorem center_integer_power (j : PairIndex I) (X : D.H (b j.val.2)) (z W : ℂ)
    (hW : ι (b j.val.2) = u W) (hx : ι (D.π (b j.val.2) X) = u z) (a : ℤ) :
    V.value (b j.val.2) (a • X) (a • z) W =
      V.value (b j.val.2) X z W ^ a := by
  cases a with
  | ofNat n =>
    simpa using PointBiextension.first_power V n _ _ _ _ hW hx
  | negSucc n =>
    have h := V.first _ X (-X) z (-z) W hW hx (by rw [map_neg,map_neg,hx,map_neg])
    rw [add_neg_cancel,add_neg_cancel,V.origin _ _ hW] at h
    have hi : V.value (b j.val.2) (-X) (-z) W = (V.value (b j.val.2) X z W)⁻¹ :=
      eq_inv_of_mul_eq_one_right h.symm
    have hh := PointBiextension.first_power V (n+1) _ (-X) (-z) _ hW
      (by rw [map_neg,map_neg,hx,map_neg])
    rw [hi] at hh
    rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, neg_smul, neg_smul, zpow_neg,
      natCast_zsmul,natCast_zsmul,zpow_natCast]
    simpa only [smul_neg,inv_pow] using hh

include eqQ eqBasis hb hp hq row period center in
theorem orbit_integer_coordinates (g : Γ) (x : MOneCoords I (ZMod N)) (a : ℤ) (ha : x.1 = (a : ZMod N)) :
    let y := columnLinear N P Q hQ fixed basis g x
    let R := tower (g • (a • Q + (basis.symm x.2).val))
    ∀ v : I → ℤ × ℤ, (∀ i, y.2.1 i = (((v i).1 : ZMod N),((v i).2 : ZMod N))) →
    ∀ m : PairIndex I → ℤ, (∀ j, y.2.2 j = (m j : ZMod N)) →
    let z := fun i => a • w i + Λ (v i) / N
    (∀ i, ι (identify ((e R).val.1 i)) = u (z i)) ∧
    ∀ j : PairIndex I,
      V.value (b j.val.2) (ψ j ((e R).val.2 j)) (z j.val.1) (N • w j.val.2) =
        V.value (b j.val.2) (ψ j ((e q).val.2 j)) (w j.val.1) (N • w j.val.2) ^ a *
          Complex.exp (-(η (v j.val.1) * w j.val.2) +
            ((m j) : ℂ) * (2 * Real.pi * Complex.I / N)) := by
  intro y R v hv m hm z
  have ht (i) : ι (identify (β.symm (y.2.1 i)).val) = u (Λ (v i) / N) := by
    rw [hv]
    exact period _
  have he : e R = a • e q + e (basisL.symm y.2).val := by
    rw [show R = _ from orbit_column_integer N P Q hQ fixed basis tower q basisL eqQ eqBasis g x a ha,
      map_add,map_zsmul]
  constructor
  · intro i
    rw [he]
    change ι (identify (a • (e q).val.1 i + (e (basisL.symm y.2).val).val.1 i)) = _
    rw [row,map_add,map_zsmul,map_add,map_zsmul,hq,ht,← map_zsmul,← map_add]
  · intro j
    have h₁ : ι (D.π (b j.val.2) (ψ j ((e q).val.2 j))) = u (w j.val.1) := by
      rw [hp,(e q).property j,hq]
    have h₂ : ι (D.π (b j.val.2) (ψ j ((e (basisL.symm y.2).val).val.2 j))) =
        u (Λ (v j.val.1) / N) := by
      rw [hp,(e (basisL.symm y.2).val).property j,row,ht]
    rw [he]
    change V.value _ (ψ j (a • (e q).val.2 j + (e (basisL.symm y.2).val).val.2 j))
      (a • w j.val.1 + Λ (v j.val.1) / N) _ = _
    rw [map_add,map_zsmul,V.first _ _ _ _ _ _ (hb _) (by rw [map_zsmul,map_zsmul,h₁,map_zsmul]) h₂,
      center_integer_power V b j _ _ _ (hb _) h₁ a,center y.2 j _ (ht _),
      hm,orbit_root_lift,Complex.exp_add]

end Q484.Height
