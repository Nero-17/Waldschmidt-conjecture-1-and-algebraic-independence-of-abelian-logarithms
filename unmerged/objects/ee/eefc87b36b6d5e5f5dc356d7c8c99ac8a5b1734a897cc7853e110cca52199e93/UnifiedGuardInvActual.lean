import Q484.SignedDirection.UnifiedGuardInvMarked
import Q484.HeightFull.ChosenJinAbscissa
namespace Q484.HeightGrid
open Q484.Height Q484.Tensor
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem guardInvAbscissa (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : D₀.toAffine.Point) (kill : N • P = 0) (nz : P ≠ 0)
    (x y : K)
    (ex : x = affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12)
    (ey : y = 2*affineCoords M.toAffine (jetLabelPoint e P) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type} (s : K) (i : V) (pt : V → L) (cut : ℕ) (c : K) (hc : g c ≠ 0) (hsmall : ‖g c‖ ≤ ((p:ℝ)^25)⁻¹) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (Y : M.toAffine.Point)
    (move : jetPointMap M g Y = jetPointMap M g (jetLabelPoint e P) +
      longGroupPoint (M.map g) W T (g s * pt i)) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((affineCoords M.toAffine Y false + M.b₂/12) - c⁻¹)⁻¹)
      (MvPolynomial.eval pt (MvPolynomial.map g (unifiedInvTotal p c (fun j : Fin (cut+1) => jinMarkedLayer p x y (β P) g₂ s i j.val)))) := by
  have label := (longShiftLabel D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow (g s * pt i)
    hg₂ hg₃ hq z t hs fx fy fb D u aff d1 d2 d3).2.1
  rw [← move,jetPointMap_coords] at label
  have em : (M.map g).b₂ = g M.b₂ := by
    simp only [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
    <;> rfl
  rw [map_inv₀,map_sub,map_inv₀,map_add,map_div₀,map_ofNat,← em,← label]
  obtain ⟨hx,hy,hb⟩ := jet_torsion_xyz_long D₀ M e β law p g pos cop card h1 h2 h3 h4 h6 P kill nz
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hp3 := one_le_pow₀ hp1 (n:=3)
  have hsmall' : ‖g c‖ ≤ ((p:ℝ)^5)⁻¹ :=
    hsmall.trans (by simpa only [one_div] using one_div_le_one_div_of_le (by linarith [one_le_pow₀ hp1 (n:=5)] : 0 < (p:ℝ)^5)
      (pow_le_pow_right₀ hp1 (by decide : 5 ≤ 25))) 
  refine (unifiedGuardInvMarked p g x y (β P) g₂ s i pt cut ?_ ?_ ?_ ?_ c hc hsmall' hq).2
  · rw [ex]
    exact hx.trans (pow_le_pow_right₀ hp1 (by decide))
  · rw [ey]
    exact hy.trans (one_le_pow₀ hp3)
  · exact hb.trans (le_self_pow₀ hp1 (by decide))
  · obtain ⟨hb₂,hb₄⟩ := long_b_integral (M.map g) h1 h2 h3 h4
    apply le_trans _ (le_self_pow₀ hp3 (by decide))
    apply norm_g₂_long p _ _ _ hb₂ hb₄
    rw [hg₂,WeierstrassCurve.c₄]
    ring

#print axioms guardInvAbscissa
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Tensor
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem guardInvNormalized (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
    (e : killedBy N M.toAffine.Point ≃+ killedBy N D₀.toAffine.Point)
    (β : D₀.toAffine.Point → K) (law : JetModelSlopeLaw D₀ M e β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f (M.c₄/12) = Λ.g₂) (hf₃ : f (M.c₆/216) = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.toAffine.Point // N • P = 0} = N^2)
    (P : D₀.toAffine.Point) (kill : N • P = 0) (nz : P ≠ 0)
    (x y : K)
    (ex : x = affineCoords M.toAffine (jetLabelPoint e P) false + M.b₂/12)
    (ey : y = 2*affineCoords M.toAffine (jetLabelPoint e P) true +
      M.a₁*affineCoords M.toAffine (jetLabelPoint e P) false + M.a₃)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type} (s : K) (i : V) (pt : V → L) (cut : ℕ) (c : K) (hc : g c ≠ 0) (hsmall : ‖g c‖ ≤ ((p:ℝ)^25)⁻¹)
    (hq : ‖g s * pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (Y : M.toAffine.Point)
    (move : jetPointMap M g Y = jetPointMap M g (jetLabelPoint e P) +
      longGroupPoint (M.map g) W T (g s * pt i)) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((affineCoords M.toAffine Y false + M.b₂/12) - c⁻¹)⁻¹)
      (MvPolynomial.eval pt (MvPolynomial.map g (unifiedInvTotal p c (fun j : Fin (cut+1) => jinMarkedLayer p x y (β P) (M.c₄/12) s i j.val)))) := by
  exact guardInvAbscissa D₀ M e β law p f g (M.c₄/12) (M.c₆/216) Λ d simple zero dz
    hf₂ hf₃ pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow s i pt cut c hc hsmall
    (by rw [WeierstrassCurve.map_c₄,map_div₀,map_ofNat])
    (by rw [WeierstrassCurve.map_c₆,map_div₀,map_ofNat]) hq z (f (β P) + ζ z) hs fx fy
    (by rw [add_sub_cancel_right]) D u aff d1 d2 d3 Y move
#print axioms guardInvNormalized
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Tensor Q484.HeightFull Q484.Signed.Direct
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
theorem guardInvActual (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    (β : D₀.Point → K) (law : JetModelSlopeLaw D₀ M (centerRestrict N (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6)) β)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (f : K →+* ℂ) (g : K →+* L) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f (M.c₄/12) = Λ.g₂) (hf₃ : f (M.c₆/216) = Λ.g₃)
    (pos : 0 < N) (cop : ¬ p ∣ N) (card : Nat.card {P : D₀.Point // N • P = 0} = N^2)
    {B G : Type} [AddCommGroup B] [AddCommGroup G]
    (φ : B ≃+ D₀.Point) (π : G →+ B) (R Q : G) (P : B) (n : ℕ)
    (kill : N • P = 0) (nz : φ P ≠ 0) (hy : φ (π Q) ≠ 0)
    (hQ : N • Q = n • R)
    [(M.map g).IsElliptic] (W T : PowerSeries L)
    (h1 : ‖g M.a₁‖ ≤ 1) (h2 : ‖g M.a₂‖ ≤ 1) (h3 : ‖g M.a₃‖ ≤ 1)
    (h4 : ‖g M.a₄‖ ≤ 1) (h6 : ‖g M.a₆‖ ≤ 1)
    (hw : LongWEquation (M.map g) W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField (M.map g) W))
    {V : Type}  (i : V) (pt : V → L) (cut : ℕ) (c : K) (hc : g c ≠ 0) (hsmall : ‖g c‖ ≤ ((p:ℝ)^25)⁻¹)
    (hz : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹)
    (z : ℂ) (hs : S z ≠ 0)
    (fx : f (markedX (φ P)) = Λ.weierstrassP z) (fy : f (markedY (φ P)) = Λ.derivWeierstrassP z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0)
    (H : AddSubgroup (M.map g).toAffine.Point) (param : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (param q).val = longGroupPoint (M.map g) W T q.val) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    rankArchTorusRow π (H.comap inc) Q = QuotientAddGroup.mk' (H.comap inc) P →
    inc (π R) = longGroupPoint (M.map g) W T (pt i) →
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1))
      (g ((markedX (φ (π Q))) - c⁻¹)⁻¹)
      (MvPolynomial.eval pt (MvPolynomial.map g (unifiedInvTotal p c (fun j : Fin (cut+1) => jinMarkedLayer p
        (markedX (φ P)) (markedY (φ P)) (β (φ P)) (M.c₄/12) ((n:K)/N) i j.val)))) := by
  intro s4 s6 inc hshift hR
  obtain ⟨hq,mv⟩ := chosenJinMove p cop n g pt i hz (M.map g) W T H param he inc π R Q P kill hQ hshift hR
  have hk : N • φ P = 0 := by rw [← map_nsmul,kill,map_zero]
  obtain ⟨ex,ey⟩ := chosenJinLabel M D₀ a1 a2 a3 a4 a6 (φ P) hk nz
  obtain ⟨my,mx,_⟩ := chosenJinActual M D₀ a1 a2 a3 a4 a6 g s4 s6 φ (π Q) hy
  have mt := chosenJinTorsion M D₀ a1 a2 a3 a4 a6 g s4 s6 φ P kill
  rw [← mx]
  refine guardInvNormalized D₀ M _ β law p f g Λ d simple zero dz hf₂ hf₃
    pos cop card (φ P) hk nz _ _ ex ey W T h1 h2 h3 h4 h6 hw hflow ((n:K)/N) i pt cut c hc hsmall
    hq z hs fx fy D u aff d1 d2 d3 _ ?_
  exact my.trans (mv.trans (congrArg (· + _) mt.symm))
#print axioms guardInvActual
end Q484.HeightGrid


