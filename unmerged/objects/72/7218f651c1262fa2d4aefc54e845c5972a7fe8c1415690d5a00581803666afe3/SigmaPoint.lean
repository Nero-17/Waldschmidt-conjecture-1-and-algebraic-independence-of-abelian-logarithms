import Q484.HeightFull.SigmaDoubleCurve
import Q484.HeightFull.ChartSlopeDisc
import Q484.HeightFull.GalMatch
import Q484.Height.ComplexEmbedding
import Q484.Height.WeierstrassAction

namespace Q484.Height.SigmaPeriods
open Q484.HeightGrid WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (d : SlopeDisc S A X Y ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, S t ≠ 0 → ∃ he, u t = Point.some (X t) (Y t/2) he)

include aff in
theorem affine_xy (x y : L) (he : (W.baseChange L).toAffine.Nonsingular x y)
    (z : ℂ) (hz : S z ≠ 0) (eq : u z = complexPointEmbedding W L (Point.some x y he)) :
    algebraMap L ℂ x = X z ∧ algebraMap L ℂ (2*y) = Y z := by
  obtain ⟨hn,hu⟩ := aff z hz
  have e := eq.symm.trans hu
  change Point.some (algebraMap L ℂ x) (algebraMap L ℂ y) _ = Point.some (X z) (Y z/2) hn at e
  have ex := congrArg (fun P : Point ((W.baseChange L).baseChange ℂ) =>
    match P with | .zero => (0:ℂ) | .some a _ _ => a) e
  have ey := congrArg (fun P : Point ((W.baseChange L).baseChange ℂ) =>
    match P with | .zero => (0:ℂ) | .some _ b _ => b) e
  change algebraMap L ℂ y = Y z/2 at ey
  exact ⟨ex,by rw [map_mul,map_ofNat,ey]; ring⟩

include h₁ h₂ h₃ aff h d in
theorem affine_dy (z : ℂ) (hz : S z ≠ 0) :
    deriv Y z = 6 * X z^2 + 2*algebraMap L ℂ (algebraMap K L W.a₄) := by
  have diff (s t : ℂ) (hs : S s ≠ 0) (ht : S t ≠ 0) :
      S (s+t) * S (s-t) = (X t-X s)*(S s^2*S t^2) := by
    have e := d.diff s trivial t trivial
    rw [d.coord s trivial hs,d.coord t trivial ht] at e
    linear_combination e
  have curve (t : ℂ) (ht : S t ≠ 0) :
      Y t^2 = 4*X t^3-(-4*algebraMap L ℂ (algebraMap K L W.a₄))*X t-
        (-4*algebraMap L ℂ (algebraMap K L W.a₆)) := by
    obtain ⟨he,_⟩ := aff t ht
    have e := he.1
    rw [equation_iff] at e
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero] at e
    linear_combination 4*e
  rw [h.ordinate_derivative diff (fun t => d.dx t trivial) _ _ curve z hz]
  ring

include h₁ h₂ h₃ aff h d in
theorem affine_coord (b : Point (W.baseChange L)) (t : ℂ)
    (eq : u t = complexPointEmbedding W L b) (ht : S t ≠ 0) :
    ∃ x y dy : L, algebraMap L ℂ x = X t ∧ algebraMap L ℂ y = Y t ∧
      algebraMap L ℂ dy = deriv Y t := by
  cases b with
  | zero =>
    obtain ⟨_,e⟩ := aff t ht
    cases eq.symm.trans e
  | some x y he =>
    obtain ⟨hx,hy⟩ := affine_xy W u aff x y he t ht eq
    refine ⟨x,2*y,6*x^2+2*algebraMap K L W.a₄,hx,hy,?_⟩
    rw [affine_dy W h₁ h₂ h₃ h d u aff t ht,map_add,map_mul,map_ofNat,map_pow,hx,map_mul,map_ofNat]

include h₁ h₂ h₃ aff h d in
theorem affine_gal (g : L ≃ₐ[K] L)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0) (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, u (log a) = complexPointEmbedding W L a) :
    letI := weierstrassAction W L
    ∀ b : Point (W.baseChange L), b ≠ 0 →
      GalMatch g (X (log b)) (X (log (g • b))) ∧
      GalMatch g (Y (log b)) (Y (log (g • b))) ∧
      GalMatch g (deriv Y (log b)) (deriv Y (log (g • b))) := by
  letI := weierstrassAction W L
  have nz (b : Point (W.baseChange L)) (hb : b ≠ 0) : S (log b) ≠ 0 := by
    rw [Ne,zeroes,law,map_eq_zero_iff _ (complexPointEmbedding_injective W L)]
    exact hb
  intro b hb
  have hbg : g • b ≠ 0 := by
    intro e
    apply hb
    simpa using congrArg (fun z => g⁻¹ • z) e
  have hs := nz b hb
  have hg := nz (g • b) hbg
  cases b with
  | zero => exact False.elim (hb rfl)
  | some x y he =>
    obtain ⟨hx,hy⟩ := affine_xy W u aff x y he _ hs (law _)
    have eq := law (g • Point.some x y he)
    change u _ = complexPointEmbedding W L (Point.map (W' := W) g.toAlgHom (Point.some x y he)) at eq
    rw [Point.map_some] at eq
    obtain ⟨hx',hy'⟩ := affine_xy W u aff _ _ _ _ hg eq
    refine ⟨⟨x,hx,hx'⟩,⟨2*y,hy,by rw [map_mul,map_ofNat]; exact hy'⟩,
      6*x^2+2*algebraMap K L W.a₄,?_,?_⟩
    · rw [affine_dy W h₁ h₂ h₃ h d u aff _ hs,map_add,map_mul,map_ofNat,map_pow,hx,map_mul,map_ofNat]
    · rw [affine_dy W h₁ h₂ h₃ h d u aff _ hg]
      change algebraMap L ℂ (g x) = _ at hx'
      simp only [map_add,map_mul,map_ofNat,map_pow,AlgEquiv.commutes,hx']

end
end Q484.Height.SigmaPeriods

