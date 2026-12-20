import Q484.HeightFull.LongShiftMarked
import Q484.HeightFull.LongDiskSlope
import Q484.HeightDisk.ZetaNeg
import Q484.HeightFull.TorsionReceivePair
namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable {k : Type} [Field k] [DecidableEq k] [DecidableEq K]

private theorem diskSlopeMarked (E : WeierstrassCurve L) [E.IsElliptic]
    (P Q : E.toAffine.Point) (np : P ≠ 0) (nq : Q ≠ 0) (ns : P+Q ≠ 0)
    (x y u v : L)
    (hx : x = affineCoords E.toAffine P false + E.b₂/12)
    (hy : y = 2*affineCoords E.toAffine P true + E.a₁*affineCoords E.toAffine P false + E.a₃)
    (hu : u = affineCoords E.toAffine Q false + E.b₂/12)
    (hv : v = 2*affineCoords E.toAffine Q true + E.a₁*affineCoords E.toAffine Q false + E.a₃)
    (ne : x ≠ u) : (y-v)/(2*(x-u)) = longDiskSlope E P Q := by
  rw [longDiskSlope,if_neg (by simp only [np,nq,ns,or_self,not_false_eq_true])]
  rw [hx,hu] at ne
  rw [hx,hy,hu,hv,add_sub_add_right_eq_sub _ _ (E.b₂/12)]
  cases P with
  | zero => exact (np rfl).elim
  | some a b ha =>
    cases Q with
    | zero => exact (nq rfl).elim
    | some c d hc =>
      have h : a ≠ c := fun e => ne (congrArg (fun z => z+E.b₂/12) e)
      change ((2*b+E.a₁*a+E.a₃)-(2*d+E.a₁*c+E.a₃))/(2*(a-c)) = E.toAffine.slope a c b d + E.a₁/2
      rw [WeierstrassCurve.Affine.slope_of_X_ne h]
      have hn := sub_ne_zero.mpr h
      field_simp
      ring
theorem longShiftDisk (D₀ : WeierstrassCurve k) (M : WeierstrassCurve K) {N : ℕ}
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
    (z t : ℂ) (hs : S z ≠ 0)
    (fx : f x = Λ.weierstrassP z) (fy : f y = Λ.derivWeierstrassP z)
    (fb : f (β P) = t - ζ z)
    (D : WeierstrassCurve.Affine ℂ) (u : ℂ →+ D.Point)
    (aff : ∀ w, S w ≠ 0 → ∃ he, u w = WeierstrassCurve.Affine.Point.some
      (Λ.weierstrassP w) (Λ.derivWeierstrassP w/2) he)
    (d1 : D.a₁ = 0) (d2 : D.a₂ = 0) (d3 : D.a₃ = 0) :
    let Y := jetPointMap M g (jetLabelPoint e P) + longGroupPoint (M.map g) W T q
    Y ≠ 0 ∧
    jetShift (initialX (g x) (g y) (g (β P)) (g g₂)) q 0 =
      affineCoords (M.map g).toAffine Y false + (M.map g).b₂/12 ∧
    jetShift (initialY (g x) (g y) (g (β P)) (g g₂)) q 0 =
      2*affineCoords (M.map g).toAffine Y true +
      (M.map g).a₁*affineCoords (M.map g).toAffine Y false + (M.map g).a₃ ∧
    jetShiftB (initialB (g x) (g y) (g (β P)) (g g₂)) q v 0 =
      g (β P) + v - longL (M.map g) W T q -
        longDiskSlope (M.map g) (jetPointMap M g (jetLabelPoint e P)) (longGroupPoint (M.map g) W T q) := by
  obtain ⟨nY,hx',hy',hb'⟩ := longShiftMarked D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q v hg₂ hg₃ hq
    z t hs fx fy fb D u aff d1 d2 d3
  refine ⟨nY,hx',hy',?_⟩
  rw [hb']
  by_cases hn : q = 0
  · have h0 : longL (M.map g) W T 0 = 0 := by
      have h := zetaNeg (M.map g) W T hw hflow 0
      rw [neg_zero] at h
      linear_combination h / 2
    rw [if_pos hn,if_pos hn,hn,h0,longGroupPoint_zero,longDiskSlope,if_pos (Or.inr (Or.inl rfl))]
  rw [if_neg hn,if_neg hn]
  have np : jetPointMap M g (jetLabelPoint e P) ≠ 0 := by
    intro h
    have he := jetPointMap_inj M g (h.trans (map_zero (jetPointMap M g)).symm)
    rw [jetLabelPoint_val e P kill] at he
    have eq : e.symm ⟨P,kill⟩ = 0 := Subtype.ext he
    exact nz (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have he : (M.map g).toAffine.Equation (longPointX (M.map g) W T q) (longPointY (M.map g) W T q) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    linear_combination (longPoint p (M.map g) W T h1 h2 h3 h4 h6 hw hflow q hq hn).1
  have eq := longGroupPoint_some (M.map g) W T q hn he
  obtain ⟨_,ax,ay,_⟩ := longReceiveValue p (M.map g) W T h1 h2 h3 h4 h6 hw hflow q hq hn
  have ne := (torsion_receive_pair D₀ M e β law p f g g₂ g₃ Λ d simple zero dz hf₂ hf₃
    pos cop card P kill nz x y ex ey W T h1 h2 h3 h4 h6 hw hflow q hg₂ hg₃ hq hn
    z t hs fx fy fb D u aff d1 d2 d3).1
  apply congrArg (fun a => g (β P) + v - longL (M.map g) W T q - a)
  refine diskSlopeMarked (M.map g) _ _ np ?_ nY _ _ _ _ ?_ ?_ ?_ ?_ ne
  · rw [eq]; intro h; cases h
  · rw [ex,jetPointMap_coords,map_add,map_div₀,map_ofNat]
    simp only [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
    <;> rfl
  · simp only [ey,jetPointMap_coords,map_add,map_mul,map_ofNat]
    <;> rfl
  · rw [eq]; exact ax
  · rw [eq]; exact ay
#print axioms longShiftDisk
end Q484.Height

