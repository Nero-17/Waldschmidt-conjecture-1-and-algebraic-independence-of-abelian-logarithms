import Q484.JointCrystal.CurveBaerEvaluation
import Q484.JointCrystal.CurveRigidPull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
attribute [local instance] curve_multiply_hom
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
variable {L : Type} [Field L] {T H H₀ : Over (Spec (.of L))}
  [GrpObj T] [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem entry75JinBaerDelta (A : AbelianVariety L) (N : ℕ)
    (q₀ : H₀ ⟶ A.variety) [IsMonHom q₀]
    (w : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w] [IsMonHom q]
    (pull : IsPullback w q q₀ (A.multiplication (N : ℤ)))
    (b₀ : T ⟶ H₀) [Mono b₀] [IsMonHom b₀]
    (ker : ∀ U (z : U ⟶ H₀), z ≫ q₀ = 1 → ∃ t, t ≫ b₀ = z)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ)) :
    ∃ δ : H ⟶ T, IsMonHom δ ∧ δ ≫ b₀ = w / (q ≫ sectionMap) ∧
      ∀ b : T ⟶ H, b ≫ w = b₀ → b ≫ q = 1 → b ≫ δ = 𝟙 T := by
  obtain ⟨δ,hd⟩ := ker H (w / (q ≫ sectionMap)) (by
    rw [GrpObj.div_comp,Category.assoc,hs,pull.w,div_eq_mul_inv,mul_inv_cancel])
  refine ⟨δ,?_,hd,?_⟩
  · apply isMonHom_of_additive
    intro U x y
    change (x.toMul * y.toMul) ≫ δ = (x.toMul ≫ δ) * (y.toMul ≫ δ)
    apply (cancel_mono b₀).mp
    rw [Category.assoc,hd,MonObj.mul_comp _ _ b₀,Category.assoc,Category.assoc,hd,
      GrpObj.comp_div,GrpObj.comp_div,GrpObj.comp_div,MonObj.mul_comp,MonObj.mul_comp]
    exact mul_div_mul_comm _ _ _ _
  · intro b hw hq
    apply (cancel_mono b₀).mp
    rw [Category.assoc,hd,GrpObj.comp_div,hw,← Category.assoc,hq,MonObj.one_comp,
      div_one,Category.id_comp]

#print axioms entry75JinBaerDelta

theorem entry75JinBaerActual {D : Type} [AddCommGroup D]
    {G₀ G X Y : Over (Spec (.of L))}
    [GrpObj G₀] [GrpObj G] [IsCommMonObj G] [IsCommMonObj H] [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L) (N : ℕ)
    (p₀ : G₀ ⟶ A.variety) (q₀ : H₀ ⟶ A.variety) [IsMonHom q₀]
    (w₁ : G ⟶ G₀) (p : G ⟶ A.variety) [IsMonHom w₁] [IsMonHom p]
    (w₂ : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w₂] [IsMonHom q]
    (pg : IsPullback w₁ p p₀ (A.multiplication (N : ℤ)))
    (ph : IsPullback w₂ q q₀ (A.multiplication (N : ℤ)))
    (hp : curveHasSections p₀) (hq : curveHasSections q₀)
    (a₀ : T ⟶ G₀) (b₀ : T ⟶ H₀) [Mono b₀] [IsMonHom b₀]
    (za : a₀ ≫ p₀ = 1) (zb : b₀ ≫ q₀ = 1)
    (ka : ∀ U (z : U ⟶ G₀), z ≫ p₀ = 1 → ∃ t, t ≫ a₀ = z)
    (kb : ∀ U (z : U ⟶ H₀), z ≫ q₀ = 1 → ∃ t, t ≫ b₀ = z)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ))
    (u : X ⟶ G) (v : X ⟶ H) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p q)
    (j : T ⟶ Y) [Mono j] [IsMonHom j] (r : Y ⟶ A.variety) [IsMonHom r]
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ t, t ≫ j = z)
    (zero : j ≫ r = 1)
    (f : X ⟶ Y) (g : G ⟶ Y) [IsMonHom f] [IsMonHom g]
    (overF : f ≫ r = u ≫ p) (overG : g ≫ r = p)
    (equivF : ∀ U (x z : U ⟶ X) (a b : U ⟶ T),
      z ≫ u ≫ w₁ = a ≫ a₀ → z ≫ v ≫ w₂ = b ≫ b₀ → z ≫ u ≫ p = 1 →
      (x*z) ≫ f = (x ≫ f) * ((a*b) ≫ j))
    (equivG : ∀ U (x z : U ⟶ G) (a : U ⟶ T), z ≫ w₁ = a ≫ a₀ → z ≫ p = 1 →
      (x*z) ≫ g = (x ≫ g) * (a ≫ j))
    (read : schemePoints Y (Over.mk (fieldSpecMap L L)) →+ D) :
    ∃ δ : H ⟶ T, IsMonHom δ ∧ δ ≫ b₀ = w₂ / (q ≫ sectionMap) ∧
      ∃ C : CurveBaerDiagram L D,
      ∀ (x : Over.mk (fieldSpecMap L L) ⟶ G) (y : Over.mk (fieldSpecMap L L) ⟶ H)
        (eq : x ≫ p = y ≫ q),
        C.Evaluates (read (Additive.ofMul (sq.lift x y eq ≫ f)))
          (read (Additive.ofMul (x ≫ g))) (read (Additive.ofMul (y ≫ δ ≫ j))) := by
  obtain ⟨a,ha,ha'⟩ := curve_pull_inclusion p₀ _ w₁ p pg a₀ za
  obtain ⟨b,hb,hb'⟩ := curve_pull_inclusion q₀ _ w₂ q ph b₀ zb
  obtain ⟨inc,hi,hj⟩ := curve_fibre_inclusion p q u v sq a b ha' hb'
  obtain ⟨δ,hδ,hd,hr⟩ := entry75JinBaerDelta A N q₀ w₂ q ph b₀ kb sectionMap hs
  have left : a ≫ g = j := by
    have h := equivG T 1 a (𝟙 T) (by rw [ha,Category.id_comp]) ha'
    simpa only [one_mul,MonObj.one_comp,Category.id_comp] using h
  have sum : inc ≫ f = (prod.fst * prod.snd) ≫ j := by
    have h := equivF _ 1 inc prod.fst prod.snd
      (by rw [← Category.assoc,hi,Category.assoc,ha])
      (by rw [← Category.assoc,hj,Category.assoc,hb])
      (by rw [← Category.assoc,hi,Category.assoc,ha',MonObj.comp_one])
    simpa only [one_mul,MonObj.one_comp] using h
  have sa := curve_pull_kernel A p₀ _ w₁ p pg a₀ ka a ha ha'
  have sb := curve_pull_kernel A q₀ _ w₂ q ph b₀ kb b hb hb'
  exact ⟨δ,hδ,hd,_,curve_baer_evaluation A p q u v sq (hp.pullback pg) (hq.pullback ph)
    a b sa sb inc hi hj j r dst zero f g δ sum left (hr b hb hb') overF overG read⟩

#print axioms entry75JinBaerActual
end Q484.JointCrystal
