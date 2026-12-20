import Q484.HeightFull.ChartSlopeDisc
import Q484.HeightFull.DivisionDistributionZero
import Q484.JointCrystal.ManyPairSlopeUnique
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 1500000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
open Q484.HeightGrid
theorem manyPairSlopeDisc (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) {S A X₀ Y₀ ζ : ℂ → ℂ} (disc : SlopeDisc S A X₀ Y₀ ζ ⊤)
    (Λ η₀ : ℤ × ℤ →+ ℂ) (sig : SigmaPeriods S Λ η₀) (inj : Function.Injective Λ)
    (z : D.toAffine.Point → ℂ)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ Λ.range)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → S (z P) ≠ 0)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      X₀ (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
      Y₀ (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃))
    (c : D.toAffine.Point → F) (hc : JetModelSlopeLaw D E e c)
    (T : D.toAffine.Point) (hT : N • T = 0) (nT : T ≠ 0)
    (v : ℤ × ℤ) (hv : z T = Λ v / N) :
    j (c T) = η₀ v / N - ζ (z T) := by
  let g := AddMonoidHom.ofInjective (f:=Λ) inj
  let η := η₀.comp g.symm.toAddMonoidHom
  have quasi (u : ℂ) (hu : S u ≠ 0) (w : Λ.range) :
      S (u+w.val) ≠ 0 ∧ ζ (u+w.val) = ζ u + η w := by
    obtain ⟨a,rfl⟩ := g.surjective w
    change S (u+Λ a) ≠ 0 ∧ ζ (u+Λ a) = ζ u + η₀ (g.symm (g a))
    rw [g.symm_apply_apply]
    obtain ⟨k,hk,eq⟩ := sig.shift a
    have hn : S (u+Λ a) ≠ 0 := by
      rw [eq]; exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hu
    have hz := sig.zeta_translation a u hu
    rw [(disc.ds _ (by trivial) hn).deriv,(disc.ds _ (by trivial) hu).deriv,
      mul_div_cancel_right₀ _ hn,mul_div_cancel_right₀ _ hu] at hz
    exact ⟨hn,hz⟩
  obtain ⟨t,ht,period⟩ := trace_period_vector N pos Λ.range η z add
  let X := fun P => affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12
  let Y := fun P => 2*affineCoords E.toAffine (jetLabelPoint e P) true +
    E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃
  let s := fun P Q => (Y P - Y Q)/(2*(X P - X Q))
  let B := fun P => t P - ζ (z P)
  have valid (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
      (np : P ≠ 0) (nq : Q ≠ 0)
      (sep : affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false) :
      N • (P+Q) = 0 ∧ P+Q ≠ 0 := by
    refine ⟨by rw [nsmul_add,hp,hq,add_zero],fun h => ?_⟩
    exact sep ((trace_slope_coordinate_iff D.toAffine P Q np nq).mpr
      (.inr (eq_neg_of_add_eq_zero_right h)))
  have law (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0)
      (np : P ≠ 0) (nq : Q ≠ 0)
      (sep : affineCoords D.toAffine P false ≠ affineCoords D.toAffine Q false) :
      B (P+Q) = B P + B Q - j (s P Q) := by
    obtain ⟨h,n⟩ := valid P Q hp hq np nq sep
    obtain ⟨w,hw,tw⟩ := period P Q hp hq
    obtain ⟨hx,hy⟩ := coords P hp np
    obtain ⟨gx,gy⟩ := coords Q hq nq
    have ne : X₀ (z P) ≠ X₀ (z Q) := by
      rw [hx,gx]
      exact j.injective.ne (fun eq => jetModelSlope_sep D E e P Q hp hq np nq sep (add_right_cancel eq))
    have nz : S (z P + z Q) ≠ 0 := by
      rw [hw]
      exact (quasi _ (mem _ h n) w).1
    have hz := (eq_div_iff (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) (sub_ne_zero.mpr ne))).mpr
      (disc.cross (by trivial) (by trivial) (mem P hp np) (mem Q hq nq) nz)
    rw [hw,(quasi _ (mem _ h n) w).2,hx,hy,gx,gy] at hz
    unfold B s X Y
    rw [map_div₀,map_sub,map_mul,map_ofNat,map_sub,← hz]
    linear_combination -tw
  obtain ⟨b,hb⟩ := jetModelSlope_descend D pos card j s B law
  have lawB : JetModelSlopeLaw D E e b := by
    intro P Q hp hq np nq sep
    obtain ⟨h,n⟩ := valid P Q hp hq np nq sep
    have he : b (P+Q) = b P + b Q - s P Q := by
      apply j.injective
      rw [map_sub,map_add,hb _ h n,hb _ hp np,hb _ hq nq,law P Q hp hq np nq sep]
    refine ⟨b P,b Q,0,0,s P Q,by rw [sub_zero],by rw [sub_zero],?_,?_⟩
    · rw [he]
    · rw [sub_zero,sub_zero]
  obtain ⟨w,hw,htw⟩ := ht T hT
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have we : w = g v := Subtype.ext (by rw [hw,hv,nsmul_eq_mul,mul_div_cancel₀ _ hn]; rfl)
  rw [we] at htw
  change (N:ℂ)*t T = η₀ (g.symm (g v)) at htw
  rw [g.symm_apply_apply] at htw
  rw [manyPairSlopeUnique D E e pos card c b hc lawB T hT nT,hb T hT nT]
  unfold B
  rw [← htw,mul_div_cancel_left₀ _ hn]
#print axioms manyPairSlopeDisc
end Q484.JointCrystal



