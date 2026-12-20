import Q484.HeightFull.LongShiftMarked
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]
theorem longPointLift (M : WeierstrassCurve K) (f : K →+* ℂ) (Λ : PeriodPair)
    {S ζ : ℂ → ℂ}
    (π : ℂ →+ (M.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      Λ.weierstrassP z = affineCoords (M.map f).toAffine (π z) false + (M.map f).b₂/12 ∧
      Λ.derivWeierstrassP z = 2*affineCoords (M.map f).toAffine (π z) true +
        (M.map f).a₁*affineCoords (M.map f).toAffine (π z) false + (M.map f).a₃)
    (surj : Function.Surjective π) (zeroes : ∀ z, S z = 0 → z ∈ Λ.lattice)
    (P : M.toAffine.Point) (nz : P ≠ 0) (b : K) :
    ∃ z t, S z ≠ 0 ∧ f (affineCoords M.toAffine P false + M.b₂/12) = Λ.weierstrassP z ∧
      f (2*affineCoords M.toAffine P true + M.a₁*affineCoords M.toAffine P false + M.a₃) =
        Λ.derivWeierstrassP z ∧ f b = t - ζ z := by
  letI : Algebra K ℂ := f.toAlgebra
  let r : M.toAffine.Point →+ (M.map f).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := M.toAffine) (Algebra.ofId K ℂ)
  have inj : Function.Injective r :=
    WeierstrassCurve.Affine.Point.map_injective (W' := M.toAffine) (Algebra.ofId K ℂ)
  have xy (a : Bool) : affineCoords (M.map f).toAffine (r P) a = f (affineCoords M.toAffine P a) := by
    cases P with
    | zero => exact (nz rfl).elim
    | some x y h => cases a <;> rfl
  obtain ⟨z,hz⟩ := surj (r P)
  have hn : z ∉ Λ.lattice := fun e => nz (inj (hz.symm.trans (((ker _).mpr e).trans (map_zero r).symm)))
  obtain ⟨hx,hy⟩ := coord z hn
  rw [hz,xy,WeierstrassCurve.map_b₂] at hx
  rw [hz,xy,xy] at hy
  refine ⟨z,f b + ζ z,fun h => hn (zeroes _ h),?_,?_,(add_sub_cancel_right _ _).symm⟩
  · simp only [map_add,map_div₀,map_ofNat]; exact hx.symm
  · simp only [map_add,map_mul,map_ofNat]; exact hy.symm

#print axioms longPointLift
theorem longShiftMarkedLift (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (q v : L) (hg₂ : g g₂ = (M.map g).c₄/12) (hg₃ : g g₃ = (M.map g).c₆/216)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)

    (π : ℂ →+ (M.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      Λ.weierstrassP z = affineCoords (M.map f).toAffine (π z) false + (M.map f).b₂/12 ∧
      Λ.derivWeierstrassP z = 2*affineCoords (M.map f).toAffine (π z) true +
        (M.map f).a₁*affineCoords (M.map f).toAffine (π z) false + (M.map f).a₃)
    (surj : Function.Surjective π) (zeroes : ∀ z, S z = 0 → z ∈ Λ.lattice)

    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    let F := longX W⁻¹ T (M.map g).b₂
    let xq := hValue F q / q^2
    let yq := (-2)*hValue (ySeries F) q / q^3
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q
    Y ≠ 0 ∧
    jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0 =
      affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
    jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0 =
      2*affineCoords (M.map g).toAffine Y true +
      (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ ∧
    jetShiftB (initialB (g x) (g y) (g (β P)) (g g₂)) q v 0 =
      g (β P) + v - (if q = 0 then 0 else q⁻¹ + hValue (derivative (sigmaLog F)) q) -
        (if q = 0 then 0 else (g y-yq)/(2*(g x-xq))) := by

  have np : jetLabelPoint e P ≠ 0 := by
    rw [jetLabelPoint_val e P kill]
    intro h
    have eq : e.symm ⟨P,kill⟩ = 0 := Subtype.ext h
    exact nz (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  obtain ⟨z,t,hs,fx,fy,fb⟩ := longPointLift (ζ := ζ) M f Λ π ker coord surj zeroes
    (jetLabelPoint e P) np (β P)
  exact longShiftMarked D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃ pos cop card
    P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q v hg₂ hg₃ hq z t hs
    (by rw [ex]; exact fx) (by rw [ey]; exact fy) fb D u aff d1 d2 d3
#print axioms longShiftMarkedLift
end Q484.Height
